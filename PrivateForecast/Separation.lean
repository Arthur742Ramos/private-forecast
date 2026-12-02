module

public import PrivateForecast.UpperBound

/-!
# Separation of non-compatible groups (proof of Theorem 3.2, lower bound, first step)

For a one-market table `q` on `Θ × S × T` we measure

* `devS`, `devT`: how far its marginals on `(θ, s)` and `(θ, t)` are from `μ` and `ν`;
* `devB i`: how far the law of `(θ, s, t_i)` is from the form `μ ⊗ g_i`, written without
  division as `μ(s_i) q_i(θ, s, z) - μ(θ, s) q_i(s_i, z)`.

The paper's quantity `d_E > 0` becomes `exists_separation`: if a group `J` is not
compatible, the total deviation `Phi J` is bounded below on the probability simplex by a
positive constant. Consequently there is `ξ > 0` such that no probability table is
`ξ`-close in every cell to being a coupling that witnesses a non-compatible group.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

section Stats
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

/-- A one-market table of weights on states, source profiles and target profiles. -/
abbrev Table (Ω : Type) (S T : I → Type) := Ω → Profile S → Profile T → ℝ

/-- Deviation of the `(θ, s)` marginal from `μ`. -/
def devS (q : Table Ω S T) (ω : Ω) (s : Profile S) : ℝ := ∑ t, q ω s t - P.weight ω s

/-- Deviation of the `(θ, t)` marginal from `ν`. -/
def devT (q : Table Ω S T) (ω : Ω) (t : Profile T) : ℝ := ∑ s, q ω s t - Q.weight ω t

/-- The probability `μ(s_i = r)`. -/
def ownMass (i : I) (r : S i) : ℝ := ∑ ω, ∑ s, (if s i = r then (1 : ℝ) else 0) * P.weight ω s

/-- The marginal of `q` on `(θ, s, t_i)`. -/
def qOwn (q : Table Ω S T) (i : I) (ω : Ω) (s : Profile S) (z : T i) : ℝ :=
  ∑ t, (if t i = z then (1 : ℝ) else 0) * q ω s t

/-- The marginal of `q` on `(s_i, t_i)`. -/
def qPair (q : Table Ω S T) (i : I) (r : S i) (z : T i) : ℝ :=
  ∑ ω, ∑ s, (if s i = r then (1 : ℝ) else 0) * qOwn q i ω s z

/-- Deviation of player `i`'s marginal from private simulation, cleared of denominators. -/
def devB (q : Table Ω S T) (i : I) (ω : Ω) (s : Profile S) (z : T i) : ℝ :=
  ownMass P i (s i) * qOwn q i ω s z - P.weight ω s * qPair q i (s i) z

/-- Every marginal cell is within `ξ`. -/
def GoodA (ξ : ℝ) (q : Table Ω S T) : Prop :=
  (∀ ω s, |devS P q ω s| ≤ ξ) ∧ ∀ ω t, |devT Q q ω t| ≤ ξ

/-- Every simulation cell of player `i` is within `ξ`. -/
def GoodB (ξ : ℝ) (q : Table Ω S T) (i : I) : Prop := ∀ ω s z, |devB P q i ω s z| ≤ ξ

/-- Total deviation of `q` from witnessing compatibility of `J`. -/
def Phi (J : Finset I) (q : Table Ω S T) : ℝ :=
  (∑ ω, ∑ s, |devS P q ω s|) + (∑ ω, ∑ t, |devT Q q ω t|) +
    ∑ i ∈ J, ∑ ω, ∑ s, ∑ z, |devB P q i ω s z|

/-- Probability tables. -/
def simplex (Ω : Type) [Fintype Ω] (S T : I → Type) [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] :
    Set (Table Ω S T) :=
  {q | (∀ ω s t, 0 ≤ q ω s t) ∧ ∑ ω, ∑ s, ∑ t, q ω s t = 1}

/-- The number of cells entering `Phi`. -/
def cellCount (Ω : Type) [Fintype Ω] (S T : I → Type) [∀ i, Fintype (S i)]
    [∀ i, Fintype (T i)] : ℕ :=
  Fintype.card Ω * Fintype.card (Profile S) + Fintype.card Ω * Fintype.card (Profile T) +
    ∑ i, Fintype.card Ω * Fintype.card (Profile S) * Fintype.card (T i)

theorem phi_le_of_good {ξ : ℝ} (hξ : 0 ≤ ξ) (J : Finset I) (q : Table Ω S T)
    (hA : GoodA P Q ξ q) (hB : ∀ i ∈ J, GoodB P ξ q i) :
    Phi P Q J q ≤ cellCount Ω S T * ξ := by
  unfold Phi cellCount
  have h1 : ∑ ω, ∑ s, |devS P q ω s| ≤ ∑ _ω : Ω, ∑ _s : Profile S, ξ :=
    sum_le_sum fun ω _ ↦ sum_le_sum fun s _ ↦ hA.1 ω s
  have h2 : ∑ ω, ∑ t, |devT Q q ω t| ≤ ∑ _ω : Ω, ∑ _t : Profile T, ξ :=
    sum_le_sum fun ω _ ↦ sum_le_sum fun t _ ↦ hA.2 ω t
  have h3 : ∑ i ∈ J, ∑ ω, ∑ s, ∑ z, |devB P q i ω s z| ≤
      ∑ i, ∑ _ω : Ω, ∑ _s : Profile S, ∑ _z : T i, ξ := by
    calc ∑ i ∈ J, ∑ ω, ∑ s, ∑ z, |devB P q i ω s z|
        ≤ ∑ i ∈ J, ∑ _ω : Ω, ∑ _s : Profile S, ∑ _z : T i, ξ :=
          sum_le_sum fun i hi ↦ sum_le_sum fun ω _ ↦ sum_le_sum fun s _ ↦
            sum_le_sum fun z _ ↦ hB i hi ω s z
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ J)
          (fun _ _ _ ↦ by positivity)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1 h2 h3
  push_cast
  rw [add_mul, add_mul, Finset.sum_mul]
  have : ∑ i, (Fintype.card Ω : ℝ) * (Fintype.card (Profile S) * (Fintype.card (T i) * ξ)) =
      ∑ i, (Fintype.card Ω : ℝ) * Fintype.card (Profile S) * Fintype.card (T i) * ξ :=
    sum_congr rfl fun i _ ↦ by ring
  linarith

theorem phi_nonneg (J : Finset I) (q : Table Ω S T) : 0 ≤ Phi P Q J q := by
  unfold Phi
  have := sum_nonneg fun i (_ : i ∈ J) ↦ sum_nonneg fun ω (_ : ω ∈ (univ : Finset Ω)) ↦
    sum_nonneg fun s (_ : s ∈ (univ : Finset (Profile S))) ↦
      sum_nonneg fun z (_ : z ∈ (univ : Finset (T i))) ↦ abs_nonneg (devB P q i ω s z)
  positivity

/-- A table with exact marginals and exact private simulation for every member of `J`
witnesses compatibility of `J`. -/
theorem compatible_of_exact [∀ i, Nonempty (T i)] (J : Finset I) (q : Table Ω S T)
    (hq : ∀ ω s t, 0 ≤ q ω s t) (hS : ∀ ω s, devS P q ω s = 0) (hT : ∀ ω t, devT Q q ω t = 0)
    (hB : ∀ i ∈ J, ∀ ω s z, devB P q i ω s z = 0) : Compatible P Q J := by
  classical
  let C : Coupling P Q :=
    { weight := q
      nonneg := hq
      left := fun ω s ↦ by have := hS ω s; unfold devS at this; linarith
      right := fun ω t ↦ by have := hT ω t; unfold devT at this; linarith }
  have hOwn0 : ∀ i ω s z, 0 ≤ qOwn q i ω s z := fun i ω s z ↦
    sum_nonneg fun t _ ↦ mul_nonneg (by split <;> norm_num) (hq ω s t)
  have hPair0 : ∀ i r z, 0 ≤ qPair q i r z := fun i r z ↦
    sum_nonneg fun ω _ ↦ sum_nonneg fun s _ ↦ mul_nonneg (by split <;> norm_num) (hOwn0 i ω s z)
  let g : (i : I) → S i → Law (T i) := fun i r ↦ conditional (qPair q i r) (hPair0 i r) uniform
  -- the total mass of `qPair` is `ownMass`
  have hsumOwn : ∀ i ω s, ∑ z, qOwn q i ω s z = P.weight ω s := by
    intro i ω s
    unfold qOwn
    rw [Finset.sum_comm]
    have : ∀ t : Profile T, ∑ z : T i, (if t i = z then (1 : ℝ) else 0) * q ω s t = q ω s t := by
      intro t; simp
    simp_rw [this]
    have := hS ω s; unfold devS at this; linarith
  have hmass : ∀ i r, mass (qPair q i r) = ownMass P i r := by
    intro i r
    unfold mass qPair ownMass
    rw [Finset.sum_comm]
    refine sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum, hsumOwn]
  have hOwnLe : ∀ i ω s z, qOwn q i ω s z ≤ P.weight ω s := by
    intro i ω s z
    rw [← hsumOwn i ω s]
    exact single_le_sum (fun z _ ↦ hOwn0 i ω s z) (mem_univ z)
  have hPLe : ∀ i ω s, P.weight ω s ≤ ownMass P i (s i) := by
    intro i ω s
    unfold ownMass
    have h1 : P.weight ω s ≤ ∑ s', (if s' i = s i then (1 : ℝ) else 0) * P.weight ω s' := by
      have := single_le_sum (f := fun s' ↦ (if s' i = s i then (1 : ℝ) else 0) * P.weight ω s')
        (fun s' _ ↦ mul_nonneg (by split <;> norm_num) (P.nonneg ω s')) (mem_univ s)
      simpa using this
    exact h1.trans (single_le_sum (f := fun ω' ↦ ∑ s', (if s' i = s i then (1 : ℝ) else 0) *
      P.weight ω' s') (fun ω' _ ↦ sum_nonneg fun s' _ ↦
        mul_nonneg (by split <;> norm_num) (P.nonneg ω' s')) (mem_univ ω))
  refine ⟨C, g, fun i hi ↦ ?_⟩
  unfold simError Rows.distance
  refine sum_eq_zero fun r _ ↦ sum_eq_zero fun z _ ↦ ?_
  have hrow : ∀ x : Ω × Profile S, C.rows (fun s ↦ s i) (fun t ↦ t i) r z x =
      g i r z * Rows.old (C.rows (fun s ↦ s i) (fun t ↦ t i)) r x := by
    intro x
    rw [Coupling.old_rows]
    by_cases hx : x.2 i = r
    · have hrows : C.rows (fun s ↦ s i) (fun t ↦ t i) r z x = qOwn q i x.1 x.2 z := by
        simp only [Coupling.rows, hx, ite_true, qOwn]
        refine sum_congr rfl fun t _ ↦ ?_
        split <;> simp [C]
      rw [hrows]
      simp only [hx, ite_true]
      have hb := hB i hi x.1 x.2 z
      unfold devB at hb
      rw [hx] at hb
      by_cases h0 : ownMass P i r = 0
      · have hP0 : P.weight x.1 x.2 = 0 := by
          have := hPLe i x.1 x.2
          rw [hx, h0] at this
          exact le_antisymm this (P.nonneg _ _)
        rw [hP0, mul_zero]
        have := hOwnLe i x.1 x.2 z
        rw [hP0] at this
        exact le_antisymm this (hOwn0 i x.1 x.2 z)
      · have hc := mass_mul_conditional (qPair q i r) (hPair0 i r) uniform z
        rw [hmass] at hc
        apply mul_left_cancel₀ h0
        calc ownMass P i r * qOwn q i x.1 x.2 z = P.weight x.1 x.2 * qPair q i r z := by
              linarith
          _ = ownMass P i r * (g i r z * P.weight x.1 x.2) := by
              rw [← hc]; simp only [g]; ring
    · simp [Coupling.rows, hx]
  rw [show (fun x ↦ g i r z * Rows.old (C.rows (fun s ↦ s i) (fun t ↦ t i)) r x) =
    C.rows (fun s ↦ s i) (fun t ↦ t i) r z from funext fun x ↦ (hrow x).symm]
  simp [tv]

end Stats

section Compact
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

theorem continuous_phi (J : Finset I) : Continuous (Phi P Q J) := by
  unfold Phi devS devT devB qPair qOwn ownMass
  fun_prop

theorem isCompact_simplex : IsCompact (simplex Ω S T) := by
  have hsub : simplex Ω S T ⊆ Set.Icc 0 1 := by
    rintro q ⟨h0, h1⟩
    refine ⟨fun ω s t ↦ h0 ω s t, fun ω s t ↦ ?_⟩
    show q ω s t ≤ 1
    rw [← h1]
    calc q ω s t ≤ ∑ t', q ω s t' := single_le_sum (fun t _ ↦ h0 ω s t) (mem_univ t)
      _ ≤ ∑ s', ∑ t', q ω s' t' :=
          single_le_sum (f := fun s' ↦ ∑ t', q ω s' t')
            (fun s _ ↦ sum_nonneg fun t _ ↦ h0 ω s t) (mem_univ s)
      _ ≤ ∑ ω', ∑ s', ∑ t', q ω' s' t' :=
          single_le_sum (f := fun ω' ↦ ∑ s', ∑ t', q ω' s' t')
            (fun ω _ ↦ sum_nonneg fun s _ ↦ sum_nonneg fun t _ ↦ h0 ω s t) (mem_univ ω)
  refine (isCompact_Icc).of_isClosed_subset ?_ hsub
  have e : simplex Ω S T = (⋂ ω, ⋂ s, ⋂ t, {q : Table Ω S T | 0 ≤ q ω s t}) ∩
      {q | ∑ ω, ∑ s, ∑ t, q ω s t = 1} := by
    ext q; simp [simplex]
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun ω ↦ isClosed_iInter fun s ↦
    isClosed_iInter fun t ↦ isClosed_le continuous_const (by fun_prop)) ?_
  exact isClosed_eq (by fun_prop) continuous_const

theorem coupling_mem_simplex (C : Coupling P Q) : C.weight ∈ simplex Ω S T := by
  refine ⟨C.nonneg, ?_⟩
  simp_rw [C.left]
  exact P.total

/-- **The constant `d_J`.** A non-compatible group stays at positive total deviation from
every probability table. -/
theorem exists_separation [∀ i, Nonempty (T i)] (hprior : P.prior = Q.prior) (J : Finset I)
    (hJ : ¬ Compatible P Q J) :
    ∃ d > 0, ∀ q ∈ simplex Ω S T, d ≤ Phi P Q J q := by
  obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_simplex (S := S) (T := T)).exists_isMinOn
    ⟨_, coupling_mem_simplex P Q (independentCoupling P Q hprior uniform)⟩
    (continuous_phi P Q J).continuousOn
  refine ⟨Phi P Q J q₀, ?_, fun q hq ↦ hmin hq⟩
  rcases (phi_nonneg P Q J q₀).lt_or_eq with h | h
  · exact h
  exfalso
  apply hJ
  have hz := h.symm
  unfold Phi at hz
  have hA := sum_nonneg fun ω (_ : ω ∈ (univ : Finset Ω)) ↦
    sum_nonneg fun s (_ : s ∈ (univ : Finset (Profile S))) ↦ abs_nonneg (devS P q₀ ω s)
  have hB := sum_nonneg fun ω (_ : ω ∈ (univ : Finset Ω)) ↦
    sum_nonneg fun t (_ : t ∈ (univ : Finset (Profile T))) ↦ abs_nonneg (devT Q q₀ ω t)
  have hC := sum_nonneg fun i (_ : i ∈ J) ↦ sum_nonneg fun ω (_ : ω ∈ (univ : Finset Ω)) ↦
    sum_nonneg fun s (_ : s ∈ (univ : Finset (Profile S))) ↦
      sum_nonneg fun z (_ : z ∈ (univ : Finset (T i))) ↦ abs_nonneg (devB P q₀ i ω s z)
  have zero2 : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ),
      (∀ a b, 0 ≤ f a b) → ∑ a, ∑ b, f a b = 0 → ∀ a b, f a b = 0 := by
    intro α β _ _ f hf h a b
    have h1 := (sum_eq_zero_iff_of_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ hf a b).mp h a
      (mem_univ a)
    exact (sum_eq_zero_iff_of_nonneg fun b _ ↦ hf a b).mp h1 b (mem_univ b)
  refine compatible_of_exact P Q J q₀ hq₀.1 (fun ω s ↦ ?_) (fun ω t ↦ ?_) (fun i hi ω s z ↦ ?_)
  · exact abs_eq_zero.mp (zero2 _ (fun _ _ ↦ abs_nonneg _) (by linarith) ω s)
  · exact abs_eq_zero.mp (zero2 _ (fun _ _ ↦ abs_nonneg _) (by linarith) ω t)
  · have h1 := (sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ J) ↦
      sum_nonneg fun ω (_ : ω ∈ (univ : Finset Ω)) ↦
        sum_nonneg fun s (_ : s ∈ (univ : Finset (Profile S))) ↦
          sum_nonneg fun z (_ : z ∈ (univ : Finset (T i))) ↦
            abs_nonneg (devB P q₀ i ω s z)).mp (by linarith) i hi
    have h2 := (sum_eq_zero_iff_of_nonneg fun ω (_ : ω ∈ (univ : Finset Ω)) ↦
      sum_nonneg fun s (_ : s ∈ (univ : Finset (Profile S))) ↦
        sum_nonneg fun z (_ : z ∈ (univ : Finset (T i))) ↦
          abs_nonneg (devB P q₀ i ω s z)).mp h1 ω (mem_univ ω)
    exact abs_eq_zero.mp (zero2 _ (fun _ _ ↦ abs_nonneg _) h2 s z)

/-- **The threshold `ξ`.** There is `ξ > 0` such that a probability table whose marginal cells
are within `ξ` cannot have the simulation cells of every member of a non-compatible group
within `ξ`. -/
theorem exists_threshold [∀ i, Nonempty (T i)] (hprior : P.prior = Q.prior) :
    ∃ ξ > 0, ∀ J, ¬ Compatible P Q J → ∀ q ∈ simplex Ω S T, GoodA P Q ξ q →
      ¬ ∀ i ∈ J, GoodB P ξ q i := by
  classical
  have hd : ∀ J : Finset I, ∃ d > 0, ¬ Compatible P Q J → ∀ q ∈ simplex Ω S T,
      d ≤ Phi P Q J q := by
    intro J
    by_cases hJ : Compatible P Q J
    · exact ⟨1, one_pos, fun h ↦ absurd hJ h⟩
    · obtain ⟨d, hd, h⟩ := exists_separation P Q hprior J hJ
      exact ⟨d, hd, fun _ ↦ h⟩
  choose d hdpos hdle using hd
  set N : ℝ := cellCount Ω S T + 1
  have hN : 0 < N := by positivity
  set d₀ := univ.inf' univ_nonempty d
  have hd₀ : 0 < d₀ := by
    obtain ⟨J, -, hJ⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Finset I)) d
    rw [show d₀ = d J from hJ]; exact hdpos J
  refine ⟨d₀ / (2 * N), by positivity, fun J hJ q hq hA hB ↦ ?_⟩
  have h1 := phi_le_of_good P Q (by positivity) J q hA hB
  have h2 := hdle J hJ q hq
  have h3 : d₀ ≤ d J := Finset.inf'_le _ (mem_univ J)
  have h4 : (cellCount Ω S T : ℝ) * (d₀ / (2 * N)) < d₀ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    have : (cellCount Ω S T : ℝ) < 2 * N := by simp only [N]; linarith [Nat.cast_nonneg (α := ℝ) (cellCount Ω S T)]
    nlinarith
  linarith

end Compact
end PrivateForecast
end
