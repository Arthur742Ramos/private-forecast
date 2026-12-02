module

public import PrivateForecast.Sec6NearPerfect

/-!
# Proposition 6.3: the lower bound

For any coupling `γ` of `μ^{⊗n}` and `ν^{⊗n}` (Example 3.5 with accuracy `α`), any private
kernels `g_i` and any `M > 0`,

  `max_i e_i(γ, g_i) ≥ ½ (1 - (1 - d)^n) - 2 n (1 - α) / M - M d`,  `d = 2 α (1 - α)`.

Let `H = {k : s_{1k} ≠ s_{2k}}` and `U_i = {k : t_{ik} ≠ s_{ik}}`. The test event of firm `i`
is `{|U_i| ≤ M, H ∩ U_i ≠ ∅}`. Its simulated probability is at most `M d` because, given
firm `i`'s own vector, the markets of `H` are i.i.d. with probability `d` (`sum_H_mul`).
Under the coupling the common vector satisfies `t_1 = t_2`, so `H ≠ ∅` forces `H` to meet some
`U_i`, and `E|U_i| ≤ 2 n (1 - α)` (Markov).
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

/-- The number of markets in which `z` differs from `r` (`|U|`). -/
def dcount {n : ℕ} (r z : Fin n → Bool) : ℝ := ∑ k, if z k = r k then 0 else 1

theorem dcount_nonneg {n : ℕ} (r z : Fin n → Bool) : 0 ≤ dcount r z :=
  sum_nonneg fun k _ ↦ by split_ifs <;> norm_num

/-- A signal profile of the two firms in `n` markets. -/
abbrev Block (n : ℕ) := Profile (fun _ : Fin 2 ↦ Fin n → Bool)

/-- The indicator of the test event `{|U_i| ≤ M, H ∩ U_i ≠ ∅}` for firm `i`. -/
def testEvent {n : ℕ} (M : ℝ) (i : Fin 2) (s : Block n) (z : Fin n → Bool) : ℝ :=
  if dcount (s i) z ≤ M ∧ ∃ k, s 0 k ≠ s 1 k ∧ z k ≠ s i k then 1 else 0

theorem testEvent_nonneg {n : ℕ} (M : ℝ) (i : Fin 2) (s : Block n) (z : Fin n → Bool) :
    0 ≤ testEvent M i s z := by unfold testEvent; split_ifs <;> norm_num

theorem testEvent_le_one {n : ℕ} (M : ℝ) (i : Fin 2) (s : Block n) (z : Fin n → Bool) :
    testEvent M i s z ≤ 1 := by unfold testEvent; split_ifs <;> norm_num

/-- The pieces of the union bound for the test event. -/
def piece {n : ℕ} (M : ℝ) (k : Fin n) (r z : Fin n → Bool) : ℝ :=
  (if z k = r k then 0 else 1) * (if dcount r z ≤ M then 1 else 0)

theorem piece_nonneg {n : ℕ} (M : ℝ) (k : Fin n) (r z : Fin n → Bool) : 0 ≤ piece M k r z := by
  unfold piece; split_ifs <;> norm_num

theorem sum_piece_le {n : ℕ} (M : ℝ) (hM : 0 ≤ M) (r z : Fin n → Bool) :
    ∑ k, piece M k r z ≤ M := by
  unfold piece
  rw [← Finset.sum_mul]
  change dcount r z * _ ≤ M
  split_ifs with h
  · linarith
  · linarith

/-- Indicator that the two firms disagree in market `k`. -/
def hk {n : ℕ} (k : Fin n) (s : Block n) : ℝ := if s 0 k = s 1 k then 0 else 1

theorem hk_nonneg {n : ℕ} (k : Fin n) (s : Block n) : 0 ≤ hk k s := by
  unfold hk; split_ifs <;> norm_num

theorem testEvent_le_sum {n : ℕ} (M : ℝ) (i : Fin 2) (s : Block n) (z : Fin n → Bool) :
    testEvent M i s z ≤ ∑ k, hk k s * piece M k (s i) z := by
  unfold testEvent
  split_ifs with h
  · obtain ⟨hM, k, hk1, hk2⟩ := h
    have hterm : hk k s * piece M k (s i) z = 1 := by
      simp [hk, piece, hk1, hk2, hM]
    rw [← hterm]
    exact single_le_sum (fun j _ ↦ mul_nonneg (hk_nonneg j s) (piece_nonneg M j _ _))
      (mem_univ k)
  · exact sum_nonneg fun j _ ↦ mul_nonneg (hk_nonneg j s) (piece_nonneg M j _ _)

theorem bool_triangle (a b c : Bool) :
    (if a = b then (0 : ℝ) else 1) ≤ (if a = c then 0 else 1) + (if b = c then 0 else 1) := by
  cases a <;> cases b <;> cases c <;> norm_num

/-- The pointwise inequality behind the actual probability of the test events. -/
theorem testEvent_pair {n : ℕ} (M : ℝ) (hM : 0 < M) (s : Block n) (t : Fin n → Bool) :
    (if s 0 = s 1 then 0 else 1) - dcount (s 0) t / M - dcount (s 1) t / M ≤
      testEvent M 0 s t + testEvent M 1 s t := by
  have a0 := testEvent_nonneg M 0 s t
  have a1 := testEvent_nonneg M 1 s t
  have d0 : 0 ≤ dcount (s 0) t / M := div_nonneg (dcount_nonneg _ _) hM.le
  have d1 : 0 ≤ dcount (s 1) t / M := div_nonneg (dcount_nonneg _ _) hM.le
  split_ifs with hs
  · linarith
  · obtain ⟨k, hk⟩ : ∃ k, s 0 k ≠ s 1 k := by
      by_contra hc; push Not at hc; exact hs (funext hc)
    have key : ∀ i : Fin 2, t k ≠ s i k → 1 - dcount (s i) t / M ≤ testEvent M i s t := by
      intro i hi
      unfold testEvent
      split_ifs with h
      · have := div_nonneg (dcount_nonneg (s i) t) hM.le; linarith
      · have hd : M < dcount (s i) t := by
          by_contra hc; push Not at hc; exact h ⟨hc, k, hk, hi⟩
        have : 1 < dcount (s i) t / M := by rw [lt_div_iff₀ hM]; linarith
        linarith
    by_cases h0 : t k = s 0 k
    · have h1 : t k ≠ s 1 k := fun h ↦ hk (h0.symm.trans h)
      linarith [key 1 h1]
    · linarith [key 0 h0]

section Coupling
variable {Ω S T : Type} [Fintype Ω] [Fintype S] [Fintype T]
  {P : Information Ω S} {Q : Information Ω T}

theorem coupling_left_marg (C : Coupling P Q) (f : Ω → S → ℝ) :
    ∑ ω, ∑ s, ∑ t, C.weight ω s t * f ω s = ∑ ω, ∑ s, P.weight ω s * f ω s := by
  simp_rw [← Finset.sum_mul, C.left]

theorem coupling_right_marg (C : Coupling P Q) (f : Ω → T → ℝ) :
    ∑ ω, ∑ s, ∑ t, C.weight ω s t * f ω t = ∑ ω, ∑ t, Q.weight ω t * f ω t := by
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, C.right]

end Coupling

section Lower
variable {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {n : ℕ}

/-! ### Computations under the power law -/

theorem pow_ind (i : Fin 2) (r : Fin n → Bool) :
    ∑ θ, ∑ s, (power (privateForecastsα α h0 h1) n).weight θ s *
      (if s i = r then 1 else 0) = (1/2) ^ n := by
  have h := sum_power_mul_prod (privateForecastsα α h0 h1) n
    (fun k _ u ↦ if u i = r k then (1 : ℝ) else 0)
  simp only [one_ind h0 h1, prod_const, card_univ, Fintype.card_fin] at h
  rw [← h]
  refine sum_congr rfl fun θ _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [ind_eq_prod]

theorem pow_ind_disagree (i : Fin 2) (r : Fin n → Bool) (k : Fin n) :
    ∑ θ, ∑ s, (power (privateForecastsα α h0 h1) n).weight θ s *
      ((if s i = r then 1 else 0) * hk k s) = (2 * α * (1 - α)) * (1/2) ^ n := by
  have h := sum_power_mul_prod (privateForecastsα α h0 h1) n
    (fun j _ u ↦ (if u i = r j then (1 : ℝ) else 0) *
      (if j = k then (if u 0 = u 1 then 0 else 1) else 1))
  have e2 : ∀ j, ∑ ω, ∑ u, (privateForecastsα α h0 h1).weight ω u *
      ((if u i = r j then (1 : ℝ) else 0) *
        (if j = k then (if u 0 = u 1 then 0 else 1) else 1)) =
      1/2 * (if j = k then 2 * α * (1 - α) else 1) := by
    intro j
    split_ifs
    · exact one_ind_disagree h0 h1 i (r j)
    · simp only [mul_one]; rw [one_ind h0 h1]
  simp only [e2, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Fintype.prod_ite_eq'] at h
  rw [mul_comm, ← h]
  refine sum_congr rfl fun θ _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [ind_eq_prod]
  rfl

theorem pow_agree_pair :
    ∑ θ, ∑ s, (power (privateForecastsα α h0 h1) n).weight θ s *
      (if s 0 = s 1 then 1 else 0) = (1 - 2 * α * (1 - α)) ^ n := by
  have h := sum_power_mul_prod (privateForecastsα α h0 h1) n
    (fun k _ u ↦ if u 0 = u 1 then (1 : ℝ) else 0)
  simp only [one_agree_pair h0 h1, prod_const, card_univ, Fintype.card_fin] at h
  rw [← h]
  refine sum_congr rfl fun θ _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [ind_eq_prod]

theorem pow_disagree_pair :
    ∑ θ, ∑ s, (power (privateForecastsα α h0 h1) n).weight θ s *
      (if s 0 = s 1 then 0 else 1) = 1 - (1 - 2 * α * (1 - α)) ^ n := by
  have e : ∀ θ s, (power (privateForecastsα α h0 h1) n).weight θ s *
      (if s 0 = s 1 then 0 else 1) = (power (privateForecastsα α h0 h1) n).weight θ s -
        (power (privateForecastsα α h0 h1) n).weight θ s * (if s 0 = s 1 then 1 else 0) := by
    intro θ s; split_ifs <;> ring
  simp only [e, Finset.sum_sub_distrib, (power (privateForecastsα α h0 h1) n).total,
    pow_agree_pair h0 h1]

theorem pow_wrong_private (i : Fin 2) (k : Fin n) :
    ∑ θ, ∑ s, (power (privateForecastsα α h0 h1) n).weight θ s *
      (if s i k = θ k then 0 else 1) = 1 - α :=
  (sum_power_single (privateForecastsα α h0 h1) n k
    (fun ω u ↦ if u i = ω then 0 else 1)).trans (one_wrong_private h0 h1 i)

theorem pow_wrong_common (i : Fin 2) (k : Fin n) :
    ∑ θ, ∑ t, (power (commonForecastα α h0 h1) n).weight θ t *
      (if t i k = θ k then 0 else 1) = 1 - α :=
  (sum_power_single (commonForecastα α h0 h1) n k
    (fun ω u ↦ if u i = ω then 0 else 1)).trans (one_wrong_common h0 h1 i)

/-- **Conditional independence.** Given firm `i`'s vector, market `k` belongs to `H` with
probability `d`. -/
theorem sum_H_mul (i : Fin 2) (k : Fin n) (φ : (Fin n → Bool) → ℝ) :
    ∑ θ, ∑ s, (power (privateForecastsα α h0 h1) n).weight θ s * (hk k s * φ (s i)) =
      (2 * α * (1 - α)) * ∑ θ, ∑ s, (power (privateForecastsα α h0 h1) n).weight θ s *
        φ (s i) := by
  have e1 : ∀ θ s, (power (privateForecastsα α h0 h1) n).weight θ s * (hk k s * φ (s i)) =
      ∑ r, φ r * ((power (privateForecastsα α h0 h1) n).weight θ s * ((if s i = r then 1 else 0) * hk k s)) := by
    intro θ s
    rw [Finset.sum_eq_single (s i)]
    · simp; ring
    · intro r _ hr; simp [Ne.symm hr]
    · simp
  have e2 : ∀ θ s, (power (privateForecastsα α h0 h1) n).weight θ s * φ (s i) = ∑ r, φ r * ((power (privateForecastsα α h0 h1) n).weight θ s * (if s i = r then 1 else 0)) := by
    intro θ s
    rw [Finset.sum_eq_single (s i)]
    · simp; ring
    · intro r _ hr; simp [Ne.symm hr]
    · simp
  simp_rw [e1, e2]
  conv_lhs => rw [sum_swap3]
  conv_rhs => rw [sum_swap3]
  simp_rw [← Finset.mul_sum]
  simp_rw [pow_ind_disagree h0 h1, pow_ind h0 h1, Finset.mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  ring

/-! ### The simulated probability of the test event -/

theorem simulated_le (g : (Fin n → Bool) → Law (Fin n → Bool)) (i : Fin 2) {M : ℝ}
    (hM : 0 ≤ M) :
    ∑ θ, ∑ s, ∑ z, (power (privateForecastsα α h0 h1) n).weight θ s * g (s i) z *
      testEvent M i s z ≤ M * (2 * α * (1 - α)) := by
  have hW : ∀ θ s, 0 ≤ (power (privateForecastsα α h0 h1) n).weight θ s := (power (privateForecastsα α h0 h1) n).nonneg
  let φ : Fin n → (Fin n → Bool) → ℝ := fun k r ↦ ∑ z, g r z * piece M k r z
  have step1 : ∀ θ s, ∑ z, (power (privateForecastsα α h0 h1) n).weight θ s * g (s i) z * testEvent M i s z ≤
      ∑ k, (power (privateForecastsα α h0 h1) n).weight θ s * (hk k s * φ k (s i)) := by
    intro θ s
    calc ∑ z, (power (privateForecastsα α h0 h1) n).weight θ s * g (s i) z * testEvent M i s z
        ≤ ∑ z, (power (privateForecastsα α h0 h1) n).weight θ s * g (s i) z * ∑ k, hk k s * piece M k (s i) z :=
          sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (testEvent_le_sum M i s z)
            (mul_nonneg (hW θ s) ((g (s i)).nonneg z))
      _ = ∑ k, (power (privateForecastsα α h0 h1) n).weight θ s * (hk k s * φ k (s i)) := by
          simp only [φ, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun k _ ↦ sum_congr rfl fun z _ ↦ ?_
          ring
  have step2 : ∑ θ, ∑ s, ∑ k, (power (privateForecastsα α h0 h1) n).weight θ s * (hk k s * φ k (s i)) =
      (2 * α * (1 - α)) * ∑ θ, ∑ s, (power (privateForecastsα α h0 h1) n).weight θ s * ∑ k, φ k (s i) := by
    conv_lhs => rw [sum_swap3]
    simp_rw [sum_H_mul h0 h1 i _ (φ _)]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum (s := (univ : Finset (Fin n)))]
    conv_rhs => rw [sum_swap3]
  have step3 : ∀ θ s, (power (privateForecastsα α h0 h1) n).weight θ s * ∑ k, φ k (s i) ≤ (power (privateForecastsα α h0 h1) n).weight θ s * M := by
    intro θ s
    refine mul_le_mul_of_nonneg_left ?_ (hW θ s)
    simp only [φ]
    rw [Finset.sum_comm]
    calc ∑ z, ∑ k, g (s i) z * piece M k (s i) z
        = ∑ z, g (s i) z * ∑ k, piece M k (s i) z := by simp_rw [Finset.mul_sum]
      _ ≤ ∑ z, g (s i) z * M :=
          sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (sum_piece_le M hM _ _)
            ((g (s i)).nonneg z)
      _ = M := by rw [← Finset.sum_mul]; have := (g (s i)).sum_one; simp [mass] at this
                  rw [this, one_mul]
  have hd : 0 ≤ 2 * α * (1 - α) := by have : 0 ≤ 1 - α := by linarith
                                      positivity
  calc ∑ θ, ∑ s, ∑ z, (power (privateForecastsα α h0 h1) n).weight θ s * g (s i) z * testEvent M i s z
      ≤ ∑ θ, ∑ s, ∑ k, (power (privateForecastsα α h0 h1) n).weight θ s * (hk k s * φ k (s i)) :=
        sum_le_sum fun θ _ ↦ sum_le_sum fun s _ ↦ step1 θ s
    _ = (2 * α * (1 - α)) * ∑ θ, ∑ s, (power (privateForecastsα α h0 h1) n).weight θ s * ∑ k, φ k (s i) := step2
    _ ≤ (2 * α * (1 - α)) * ∑ θ, ∑ s, (power (privateForecastsα α h0 h1) n).weight θ s * M :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun θ _ ↦ sum_le_sum fun s _ ↦ step3 θ s) hd
    _ = M * (2 * α * (1 - α)) := by
        simp_rw [← Finset.sum_mul]
        rw [(power (privateForecastsα α h0 h1) n).total]
        ring

/-! ### The actual probability of the test events -/

theorem power_common_zero (θ : Fin n → Bool) (t : Block n) (ht : t 0 ≠ t 1) :
    (power (commonForecastα α h0 h1) n).weight θ t = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, t 0 k ≠ t 1 k := by
    by_contra hc; push Not at hc; exact ht (funext hc)
  refine prod_eq_zero (mem_univ k) ?_
  simp [commonForecastα, market, hk]

theorem coupling_zero (C : Coupling (power (privateForecastsα α h0 h1) n)
    (power (commonForecastα α h0 h1) n)) (θ : Fin n → Bool) (s t : Block n)
    (ht : t 0 ≠ t 1) : C.weight θ s t = 0 := by
  have hr := C.right θ t
  rw [power_common_zero h0 h1 θ t ht] at hr
  exact (sum_eq_zero_iff_of_nonneg (fun s _ ↦ C.nonneg θ s t)).mp hr s (mem_univ _)

theorem coupling_dcount_le (C : Coupling (power (privateForecastsα α h0 h1) n)
    (power (commonForecastα α h0 h1) n)) (i : Fin 2) :
    ∑ θ, ∑ s, ∑ t, C.weight θ s t * dcount (s i) (t i) ≤ 2 * n * (1 - α) := by
  have hpt : ∀ θ s t, C.weight θ s t * dcount (s i) (t i) ≤
      ∑ k, (C.weight θ s t * (if t i k = θ k then 0 else 1) +
        C.weight θ s t * (if s i k = θ k then 0 else 1)) := by
    intro θ s t
    unfold dcount
    rw [Finset.mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (bool_triangle _ _ _) (C.nonneg θ s t)
  calc ∑ θ, ∑ s, ∑ t, C.weight θ s t * dcount (s i) (t i)
      ≤ ∑ θ, ∑ s, ∑ t, ∑ k, (C.weight θ s t * (if t i k = θ k then 0 else 1) +
        C.weight θ s t * (if s i k = θ k then 0 else 1)) :=
        sum_le_sum fun θ _ ↦ sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦ hpt θ s t
    _ = ∑ k, (∑ θ, ∑ s, ∑ t, C.weight θ s t * (if t i k = θ k then 0 else 1) +
        ∑ θ, ∑ s, ∑ t, C.weight θ s t * (if s i k = θ k then 0 else 1)) := by
        rw [sum_swap4]
        simp only [Finset.sum_add_distrib]
    _ = ∑ _k : Fin n, ((1 - α) + (1 - α)) := by
        refine sum_congr rfl fun k _ ↦ ?_
        rw [coupling_right_marg C (fun θ t ↦ if t i k = θ k then 0 else 1),
          coupling_left_marg C (fun θ s ↦ if s i k = θ k then 0 else 1),
          pow_wrong_common h0 h1, pow_wrong_private h0 h1]
    _ = 2 * n * (1 - α) := by simp; ring

/-! ### The lower bound -/

theorem sum_simError_nearPerfect_ge (C : Coupling (power (privateForecastsα α h0 h1) n)
    (power (commonForecastα α h0 h1) n))
    (g : (i : Fin 2) → (Fin n → Bool) → Law (Fin n → Bool)) {M : ℝ} (hM : 0 < M) :
    1 - (1 - 2 * α * (1 - α)) ^ n - 4 * (n * (1 - α) / M) - 2 * (M * (2 * α * (1 - α))) ≤
      simError C 0 (g 0) + simError C 1 (g 1) := by
  have T : ∀ i : Fin 2, ∑ θ, ∑ s, ∑ t, C.weight θ s t * testEvent M i s (t i) ≤
      (∑ θ, ∑ s, ∑ z, (power (privateForecastsα α h0 h1) n).weight θ s * g i (s i) z *
        testEvent M i s z) + simError C i (g i) := fun i ↦
    event_le_simulated C (fun s ↦ s i) (fun t ↦ t i) (g i) (fun _ s z ↦ testEvent M i s z)
      (fun _ _ _ ↦ testEvent_nonneg _ _ _ _) (fun _ _ _ ↦ testEvent_le_one _ _ _ _)
  have T0 := T 0
  have T1 := T 1
  have S0 := simulated_le h0 h1 (g 0) 0 hM.le
  have S1 := simulated_le h0 h1 (g 1) 1 hM.le
  have hH : ∑ θ, ∑ s, ∑ t, C.weight θ s t * (if s 0 = s 1 then 0 else 1) =
      1 - (1 - 2 * α * (1 - α)) ^ n :=
    (coupling_left_marg C (fun _ s ↦ if s 0 = s 1 then 0 else 1)).trans (pow_disagree_pair h0 h1)
  have hd0 := coupling_dcount_le h0 h1 C 0
  have hd1 := coupling_dcount_le h0 h1 C 1
  have hpt : ∀ θ s t, C.weight θ s t * (if s 0 = s 1 then 0 else 1) -
      C.weight θ s t * dcount (s 0) (t 0) / M - C.weight θ s t * dcount (s 1) (t 1) / M ≤
      C.weight θ s t * testEvent M 0 s (t 0) + C.weight θ s t * testEvent M 1 s (t 1) := by
    intro θ s t
    by_cases ht : t 0 = t 1
    · have h := mul_le_mul_of_nonneg_left (testEvent_pair M hM s (t 0)) (C.nonneg θ s t)
      rw [← ht]
      have e : C.weight θ s t * ((if s 0 = s 1 then 0 else 1) - dcount (s 0) (t 0) / M -
          dcount (s 1) (t 0) / M) = C.weight θ s t * (if s 0 = s 1 then 0 else 1) -
          C.weight θ s t * dcount (s 0) (t 0) / M -
          C.weight θ s t * dcount (s 1) (t 0) / M := by ring
      linarith
    · simp [coupling_zero h0 h1 C θ s t ht]
  have hsum := sum_le_sum fun θ (_ : θ ∈ univ) ↦ sum_le_sum fun s (_ : s ∈ univ) ↦
    sum_le_sum fun t (_ : t ∈ univ) ↦ hpt θ s t
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  have q0 : (∑ θ, ∑ s, ∑ t, C.weight θ s t * dcount (s 0) (t 0)) / M ≤
      2 * (n * (1 - α) / M) := by
    rw [mul_div_assoc', ← mul_assoc]; exact div_le_div_of_nonneg_right hd0 hM.le
  have q1 : (∑ θ, ∑ s, ∑ t, C.weight θ s t * dcount (s 1) (t 1)) / M ≤
      2 * (n * (1 - α) / M) := by
    rw [mul_div_assoc', ← mul_assoc]; exact div_le_div_of_nonneg_right hd1 hM.le
  linarith

/-- **Proposition 6.3, lower bound (statistical form).** For every `M > 0`,
`η_n ≥ ½ (1 - (1 - d)^n) - 2 n (1 - α) / M - M d`. -/
theorem eta_nearPerfect_ge (n : ℕ) {M : ℝ} (hM : 0 < M) :
    (1 - (1 - 2 * α * (1 - α)) ^ n) / 2 - 2 * n * (1 - α) / M - M * (2 * α * (1 - α)) ≤
      eta (power (privateForecastsα α h0 h1) n) (power (commonForecastα α h0 h1) n) := by
  refine le_csInf (Comparison.free_nonempty _ _ _ _ (fun _ ↦ idLawSix (fun _ ↦ false))
    (powerCoupling (copyCouplingα h0 h1 0) n)) ?_
  rintro e ⟨-, C, g, hg⟩
  have h := sum_simError_nearPerfect_ge h0 h1 C g hM
  have e0 : simError C 0 (g 0) ≤ e := hg 0
  have e1 : simError C 1 (g 1) ≤ e := hg 1
  have : 2 * (n : ℝ) * (1 - α) / M = 2 * (n * (1 - α) / M) := by ring
  rw [this]
  linarith

/-- **Proposition 6.3, lower bound.** `R_n ≥ ½ (1 - (1 - d)^n) - 2 n (1 - α) / M - M d`. -/
theorem marketCost_nearPerfect_ge (n : ℕ) {M : ℝ} (hM : 0 < M) :
    (1 - (1 - 2 * α * (1 - α)) ^ n) / 2 - 2 * n * (1 - α) / M - M * (2 * α * (1 - α)) ≤
      marketCost (privateForecastsα α h0 h1) (commonForecastα α h0 h1) n := by
  unfold marketCost cost
  rw [operational_eq_statistical _ _ (power_prior_eq (same_priorα h0 h1) n)]
  exact eta_nearPerfect_ge h0 h1 n hM

end Lower

/-! ## The limit -/

theorem one_sub_ge_exp {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Real.exp (-(d / (1 - d))) ≤ 1 - d := by
  have h := Real.add_one_le_exp (d / (1 - d))
  have e : d / (1 - d) + 1 = (1 - d)⁻¹ := by
    have : (1 - d) ≠ 0 := by linarith
    field_simp
    ring
  rw [e] at h
  rw [Real.exp_neg]
  calc (Real.exp (d / (1 - d)))⁻¹ ≤ ((1 - d)⁻¹)⁻¹ :=
        inv_anti₀ (inv_pos.mpr (by linarith)) h
    _ = 1 - d := inv_inv _

/-- If `d_n → 0` and `n d_n → c` then `(1 - d_n)^n → e^{-c}`. -/
theorem tendsto_one_sub_pow (d : ℕ → ℝ) (hd0 : ∀ n, 0 ≤ d n) (hd1 : ∀ n, d n < 1)
    (hd : Tendsto d atTop (𝓝 0)) {c : ℝ} (hc : Tendsto (fun n : ℕ ↦ n * d n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (1 - d n) ^ n) atTop (𝓝 (Real.exp (-c))) := by
  have hup : ∀ n : ℕ, (1 - d n) ^ n ≤ Real.exp (-(n * d n)) := by
    intro n
    rw [neg_mul_eq_mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith [hd1 n]) (by linarith [Real.add_one_le_exp (-d n)]) n
  have hlow : ∀ n : ℕ, Real.exp (-(n * (d n / (1 - d n)))) ≤ (1 - d n) ^ n := by
    intro n
    rw [neg_mul_eq_mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (one_sub_ge_exp (hd0 n) (hd1 n)) n
  have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(n * d n))) atTop (𝓝 (Real.exp (-c))) :=
    (Real.continuous_exp.tendsto _).comp hc.neg
  have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-(n * (d n / (1 - d n))))) atTop
      (𝓝 (Real.exp (-c))) := by
    have : Tendsto (fun n : ℕ ↦ n * (d n / (1 - d n))) atTop (𝓝 (c / (1 - 0))) := by
      have := hc.div (tendsto_const_nhds.sub hd) (by norm_num : (1 : ℝ) - 0 ≠ 0)
      refine this.congr fun n ↦ ?_
      simp only [Pi.div_apply]
      ring
    rw [sub_zero, div_one] at this
    exact (Real.continuous_exp.tendsto _).comp this.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1 hlow hup

/-- **Proposition 6.3 (near-perfect forecasts).** In Example 3.5 with accuracy
`α_n = 1 - q_n`, if `n q_n → λ ∈ [0, ∞)` then `R_n → ½ (1 - e^{-2λ})`.
(The hypothesis `q_n → 0` of the paper follows from `n q_n → λ`.) -/
theorem tendsto_nearPerfect (q : ℕ → ℝ) (hq0 : ∀ n, 0 ≤ q n) (hq1 : ∀ n, q n ≤ 1) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ ↦ n * q n) atTop (𝓝 lam)) :
    Tendsto (fun n ↦ marketCost (privateForecastsα (1 - q n) (by linarith [hq1 n])
        (by linarith [hq0 n])) (commonForecastα (1 - q n) (by linarith [hq1 n])
        (by linarith [hq0 n])) n) atTop (𝓝 ((1 - Real.exp (-(2 * lam))) / 2)) := by
  -- `q_n → 0`
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto q atTop (𝓝 0) := by
    have := hlam.mul hinv
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  set d : ℕ → ℝ := fun n ↦ 2 * (1 - q n) * (1 - (1 - q n)) with hd_def
  have hd0 : ∀ n, 0 ≤ d n := fun n ↦ by
    have := hq0 n; have := hq1 n
    simp only [hd_def]; nlinarith
  have hd1 : ∀ n, d n < 1 := fun n ↦ by
    simp only [hd_def]; nlinarith [sq_nonneg (2 * q n - 1)]
  have hdlim : Tendsto d atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hq).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1:ℝ))).sub hq))
    have := this.const_mul 2
    simp only [sub_zero, sub_self, mul_zero] at this
    refine this.congr fun n ↦ ?_
    simp only [hd_def]; ring
  have hnd : Tendsto (fun n : ℕ ↦ n * d n) atTop (𝓝 (2 * lam)) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hq).mul hlam).const_mul 2
    simp only [sub_zero, one_mul] at this
    refine this.congr fun n ↦ ?_
    simp only [hd_def]; ring
  have hpow := tendsto_one_sub_pow d hd0 hd1 hdlim hnd
  have hmain : Tendsto (fun n : ℕ ↦ (1 - (1 - d n) ^ n) / 2) atTop
      (𝓝 ((1 - Real.exp (-(2 * lam))) / 2)) :=
    (tendsto_const_nhds.sub hpow).div_const 2
  -- error terms with `M = √n`
  have hsq : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have herr : Tendsto (fun n : ℕ ↦ 2 * (n * q n) * (Real.sqrt n)⁻¹ +
      2 * (1 - q n) * (n * q n) * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    have a := (hlam.const_mul 2).mul hsq
    have b := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hq).const_mul 2).mul hlam).mul hsq
    simpa using a.add b
  have hlow : Tendsto (fun n : ℕ ↦ (1 - (1 - d n) ^ n) / 2 -
      (2 * (n * q n) * (Real.sqrt n)⁻¹ + 2 * (1 - q n) * (n * q n) * (Real.sqrt n)⁻¹))
      atTop (𝓝 ((1 - Real.exp (-(2 * lam))) / 2)) := by
    simpa using hmain.sub herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hmain ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
    have h := marketCost_nearPerfect_ge (α := 1 - q n) (by linarith [hq1 n]) (by linarith [hq0 n]) n hs
    refine le_trans (le_of_eq ?_) h
    have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
    have hk : (n : ℝ) * (Real.sqrt n)⁻¹ = Real.sqrt n := by
      rw [mul_inv_eq_iff_eq_mul₀ hs.ne']; exact hss.symm
    have e1 : 2 * (n : ℝ) * (1 - (1 - q n)) / Real.sqrt n = 2 * (n * q n) * (Real.sqrt n)⁻¹ := by
      ring
    have e2 : Real.sqrt n * (2 * (1 - q n) * (1 - (1 - q n))) =
        2 * (1 - q n) * (n * q n) * (Real.sqrt n)⁻¹ := by
      rw [show 2 * (1 - q n) * (n * q n) * (Real.sqrt n)⁻¹ =
        2 * (1 - q n) * q n * ((n : ℝ) * (Real.sqrt n)⁻¹) by ring, hk]
      ring
    rw [e1, e2]
    simp only [hd_def]
    ring
  · exact Eventually.of_forall fun n ↦ marketCost_nearPerfect_le _ _ n

end PrivateForecast
end
