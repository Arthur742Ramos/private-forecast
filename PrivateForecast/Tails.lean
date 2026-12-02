module

public import PrivateForecast.Empirical

/-!
# Tail bounds for the empirical deviations (proof of Theorem 3.2, lower bound)

* `marginal_tail`: under `μ^{⊗n}` (or `ν^{⊗n}`) one marginal cell of the empirical law is
  more than `ξ` away from its mean with probability at most `2 exp(-ξ² n / 2)`.
* `simulated_tail`: under the simulated law `μ^{⊗n} ⊗ G_i`, whatever the block kernel `G_i`,
  one simulation cell of player `i` exceeds `ξ` with probability at most `2 exp(-ξ² n / 2)`.
  Conditionally on the player's own source and target blocks the hidden market data are
  independent with laws `p_i(· | s_i^k)`, which is what makes the cell centred.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

section Tails
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

theorem weight_le_one {X : Type} [Fintype X] (R : Information Ω X) (ω : Ω) (x : X) :
    R.weight ω x ≤ 1 := by
  rw [← R.total]
  calc R.weight ω x ≤ ∑ x', R.weight ω x' := single_le_sum (fun x _ ↦ R.nonneg ω x) (mem_univ x)
    _ ≤ ∑ ω', ∑ x', R.weight ω' x' := single_le_sum (f := fun ω' ↦ ∑ x', R.weight ω' x')
          (fun ω _ ↦ sum_nonneg fun x _ ↦ R.nonneg ω x) (mem_univ ω)

theorem abs_sub_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a - b| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem ind_lt_le {n : ℕ} (hn : 0 < n) {ξ v : ℝ} :
    (if ξ < |(1 / n : ℝ) * v| then (1 : ℝ) else 0) ≤ if n * ξ ≤ |v| then 1 else 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases h : ξ < |(1 / n : ℝ) * v|
  · have : n * ξ ≤ |v| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n), one_div, inv_mul_eq_div,
        lt_div_iff₀ hn'] at h
      linarith
    rw [ite_eq_left h, ite_eq_left this]
  · rw [ite_eq_right h]; split <;> norm_num

/-- Tail bound for one marginal cell of the empirical law under `μ^{⊗ n}`. -/
theorem marginal_tail {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (R : Information Ω (Profile U)) {n : ℕ} (hn : 0 < n) (ω₀ : Ω) (a₀ : Profile U) {ξ : ℝ}
    (hξ : 0 ≤ ξ) :
    ∑ θ, ∑ u, (power R n).weight θ u *
      (if ξ < |(1 / n : ℝ) * ∑ k, ((if θ k = ω₀ ∧ market u k = a₀ then 1 else 0) -
        R.weight ω₀ a₀)| then 1 else 0) ≤ 2 * Real.exp (-(ξ ^ 2 / 2) * n) := by
  unfold power
  dsimp only
  rw [sum_power_pi R.weight]
  let p : Fin n → Ω × Profile U → ℝ := fun _ y ↦ R.weight y.1 y.2
  let f : Fin n → Ω × Profile U → ℝ := fun _ y ↦ (if y = (ω₀, a₀) then 1 else 0) - R.weight ω₀ a₀
  have hp1 : ∀ k, ∑ y, p k y = 1 := fun k ↦ by
    simp only [p, Fintype.sum_prod_type]; exact R.total
  refine le_trans (sum_le_sum fun x _ ↦ ?_) (concentration hn p (fun k y ↦ R.nonneg _ _) hp1 f
    (fun k y ↦ abs_sub_le_one (by split <;> norm_num) (by split <;> norm_num) (R.nonneg _ _)
      (weight_le_one R _ _)) (fun k ↦ ?_) hξ)
  · refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun k _ ↦ R.nonneg _ _)
    have e : ∀ k, ((if (x k).1 = ω₀ ∧ market ((marketEquiv U n).symm fun k ↦ (x k).2) k = a₀
        then (1 : ℝ) else 0) - R.weight ω₀ a₀) = f k (x k) := by
      intro k
      simp only [f]
      congr 1
      have : (x k = (ω₀, a₀)) ↔ ((x k).1 = ω₀ ∧ (x k).2 = a₀) := Prod.ext_iff
      by_cases h : (x k).1 = ω₀ ∧ (x k).2 = a₀
      · rw [ite_eq_left (this.mpr h)]; exact ite_eq_left h
      · rw [ite_eq_right (fun h' ↦ h (this.mp h'))]; exact ite_eq_right h
    simp_rw [e]
    exact ind_lt_le hn
  · simp only [p, f, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', mem_univ, ite_true, ← Finset.sum_mul]
    rw [hp1 k]
    ring


section Simulated
variable {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)] (P : Information Ω (Profile S))

theorem ownMass_nonneg (i : I) (r : S i) : 0 ≤ ownMass P i r :=
  sum_nonneg fun ω _ ↦ sum_nonneg fun s _ ↦ mul_nonneg (by split <;> norm_num) (P.nonneg ω s)

theorem sum_ownMass (i : I) : ∑ r, ownMass P i r = 1 := by
  unfold ownMass
  rw [Finset.sum_comm]
  refine (sum_congr rfl fun ω _ ↦ ?_).trans P.total
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  simp

theorem ownMass_le_one (i : I) (r : S i) : ownMass P i r ≤ 1 := by
  rw [← sum_ownMass P i]
  exact single_le_sum (fun r _ ↦ ownMass_nonneg P i r) (mem_univ r)

/-- Weight of a market-level pair restricted to an own source signal. -/
def restricted (i : I) (r : S i) (y : Ω × Profile S) : ℝ :=
  (if y.2 i = r then 1 else 0) * P.weight y.1 y.2

theorem sum_restricted (i : I) (r : S i) : ∑ y, restricted P i r y = ownMass P i r := by
  simp only [restricted, Fintype.sum_prod_type, ownMass]

theorem restricted_nonneg (i : I) (r : S i) (y : Ω × Profile S) : 0 ≤ restricted P i r y :=
  mul_nonneg (by split <;> norm_num) (P.nonneg _ _)

theorem restricted_le (i : I) (r : S i) (y : Ω × Profile S) :
    restricted P i r y ≤ ownMass P i r := by
  rw [← sum_restricted]
  exact single_le_sum (fun y _ ↦ restricted_nonneg P i r y) (mem_univ y)

/-- The `k`-th centred term of a simulation cell. -/
def cellTerm (i : I) (ω₀ : Ω) (a₀ : Profile S) (c : Prop) [Decidable c] (y : Ω × Profile S) :
    ℝ :=
  (if y.2 i = a₀ i ∧ c then 1 else 0) *
    (ownMass P i (a₀ i) * (if y = (ω₀, a₀) then 1 else 0) - P.weight ω₀ a₀)

theorem abs_cellTerm_le (i : I) (ω₀ : Ω) (a₀ : Profile S) (c : Prop) [Decidable c]
    (y : Ω × Profile S) : |cellTerm P i ω₀ a₀ c y| ≤ 1 := by
  unfold cellTerm
  split
  · rw [one_mul]
    apply abs_sub_le_one
    · exact mul_nonneg (ownMass_nonneg P _ _) (by split <;> norm_num)
    · calc ownMass P i (a₀ i) * (if y = (ω₀, a₀) then 1 else 0) ≤ 1 * 1 :=
            mul_le_mul (ownMass_le_one P _ _) (by split <;> norm_num) (by split <;> norm_num)
              zero_le_one
        _ = 1 := one_mul 1
    · exact P.nonneg _ _
    · exact weight_le_one P _ _
  · simp

theorem cellTerm_mean (i : I) (ω₀ : Ω) (a₀ : Profile S) (c : Prop) [Decidable c] (r : S i)
    (hr : ownMass P i r ≠ 0) :
    ∑ y, restricted P i r y / ownMass P i r * cellTerm P i ω₀ a₀ c y = 0 := by
  by_cases hc : r = a₀ i ∧ c
  · obtain ⟨rfl, hc⟩ := hc
    have h1 : ∀ y, restricted P i (a₀ i) y / ownMass P i (a₀ i) * cellTerm P i ω₀ a₀ c y =
        (if y = (ω₀, a₀) then P.weight ω₀ a₀ else 0) -
          restricted P i (a₀ i) y / ownMass P i (a₀ i) * P.weight ω₀ a₀ := by
      intro y
      unfold cellTerm restricted
      by_cases hy : y = (ω₀, a₀)
      · subst hy
        simp only [hc, and_true, ite_true]
        field_simp
      · by_cases hyi : y.2 i = a₀ i
        · simp only [hyi, hc, and_self, ite_true, ite_eq_right hy]
          ring
        · simp only [hyi, false_and, ite_false, ite_eq_right hy]
          ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (mem_univ _), ← Finset.sum_mul,
      ← Finset.sum_div, sum_restricted, div_self hr, one_mul, sub_self]
  · refine sum_eq_zero fun y _ ↦ ?_
    unfold cellTerm restricted
    by_cases hyi : y.2 i = r
    · have : ¬ (y.2 i = a₀ i ∧ c) := fun h ↦ hc ⟨hyi ▸ h.1, h.2⟩
      simp [this]
    · simp [hyi]

/-- Tail bound for one simulation cell of player `i` under the simulated law, for every block
kernel. -/
theorem simulated_tail {n : ℕ} (hn : 0 < n) (i : I) (G : (Fin n → S i) → Law (Fin n → T i))
    (ω₀ : Ω) (a₀ : Profile S) (z₀ : T i) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∑ θ, ∑ s, ∑ z, (power P n).weight θ s * G (s i) z *
      (if ξ < |devBblock P i θ s z ω₀ a₀ z₀| then 1 else 0) ≤
        2 * Real.exp (-(ξ ^ 2 / 2) * n) := by
  set e := 2 * Real.exp (-(ξ ^ 2 / 2) * n)
  have he : 0 ≤ e := by positivity
  rw [sum_swap3]
  -- indicator of the cell, as a function of the vector of market pairs
  let ind : (Fin n → Ω × Profile S) → (Fin n → T i) → ℝ := fun x z ↦
    if ξ < |devBblock P i (fun k ↦ (x k).1) ((marketEquiv S n).symm fun k ↦ (x k).2) z ω₀ a₀ z₀|
    then 1 else 0
  have step1 : ∀ z, ∑ θ, ∑ s, (power P n).weight θ s * G (s i) z *
      (if ξ < |devBblock P i θ s z ω₀ a₀ z₀| then 1 else 0) =
      ∑ x : Fin n → Ω × Profile S, (∏ k, P.weight (x k).1 (x k).2) *
        (G (fun k ↦ (x k).2 i) z * ind x z) := by
    intro z
    simp_rw [mul_assoc]
    exact sum_power_pi P.weight (fun θ s ↦ G (s i) z *
      (if ξ < |devBblock P i θ s z ω₀ a₀ z₀| then 1 else 0))
  simp_rw [step1]
  -- the key bound for a fixed own source block `r`
  have key : ∀ (r : Fin n → S i) (z : Fin n → T i),
      ∑ x : Fin n → Ω × Profile S, (∏ k, restricted P i (r k) (x k)) * ind x z ≤
        (∏ k, ownMass P i (r k)) * e := by
    intro r z
    by_cases hr : ∀ k, ownMass P i (r k) ≠ 0
    · let p : Fin n → Ω × Profile S → ℝ := fun k y ↦ restricted P i (r k) y / ownMass P i (r k)
      let f : Fin n → Ω × Profile S → ℝ := fun k y ↦ cellTerm P i ω₀ a₀ (z k = z₀) y
      have hsplit : ∀ x : Fin n → Ω × Profile S, ∏ k, restricted P i (r k) (x k) =
          (∏ k, ownMass P i (r k)) * ∏ k, p k (x k) := by
        intro x
        rw [← Finset.prod_mul_distrib]
        refine prod_congr rfl fun k _ ↦ ?_
        simp only [p]
        field_simp [hr k]
      have hconc := concentration hn p
        (fun k y ↦ div_nonneg (restricted_nonneg P i _ y) (ownMass_nonneg P i _))
        (fun k ↦ by simp only [p]; rw [← Finset.sum_div, sum_restricted, div_self (hr k)])
        f (fun k y ↦ abs_cellTerm_le P i ω₀ a₀ _ y)
        (fun k ↦ cellTerm_mean P i ω₀ a₀ _ (r k) (hr k)) hξ
      simp_rw [hsplit, mul_assoc]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun x _ ↦ ?_) hconc)
        (prod_nonneg fun k _ ↦ ownMass_nonneg P i _)
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun k _ ↦
        div_nonneg (restricted_nonneg P i _ _) (ownMass_nonneg P i _))
      have hsum : ∑ k, f k (x k) = n * devBblock P i (fun k ↦ (x k).1)
          ((marketEquiv S n).symm fun k ↦ (x k).2) z ω₀ a₀ z₀ := by
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        unfold devBblock
        rw [← mul_assoc, mul_one_div_cancel hn', one_mul]
        refine sum_congr rfl fun k _ ↦ ?_
        simp only [f, cellTerm]
        have hc : ((x k).1 = ω₀ ∧ market ((marketEquiv S n).symm fun k ↦ (x k).2) k = a₀) ↔
            x k = (ω₀, a₀) := by
          constructor
          · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
          · rintro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        by_cases h : x k = (ω₀, a₀)
        · rw [ite_eq_left h, ite_eq_left (hc.mpr h)]; rfl
        · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hc.mp h'))]; rfl
      have := ind_lt_le (n := n) hn (ξ := ξ) (v := n * devBblock P i (fun k ↦ (x k).1)
        ((marketEquiv S n).symm fun k ↦ (x k).2) z ω₀ a₀ z₀)
      rw [← mul_assoc, one_div_mul_cancel (by exact_mod_cast hn.ne'), one_mul] at this
      rw [hsum]
      exact this
    · push Not at hr
      obtain ⟨k, hk⟩ := hr
      have hz : ∀ x : Fin n → Ω × Profile S, ∏ k, restricted P i (r k) (x k) = 0 := by
        intro x
        refine prod_eq_zero (mem_univ k) (le_antisymm ?_ (restricted_nonneg P i _ _))
        rw [← hk]; exact restricted_le P i _ _
      simp only [hz, zero_mul, sum_const_zero]
      exact mul_nonneg (prod_nonneg fun k _ ↦ ownMass_nonneg P i _) he
  -- group by the own source block
  have group : ∀ z, ∑ x : Fin n → Ω × Profile S, (∏ k, P.weight (x k).1 (x k).2) *
      (G (fun k ↦ (x k).2 i) z * ind x z) =
      ∑ r : Fin n → S i, G r z * ∑ x : Fin n → Ω × Profile S,
        (∏ k, restricted P i (r k) (x k)) * ind x z := by
    intro z
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (fun k ↦ (x k).2 i)]
    · have : ∏ k, restricted P i ((x k).2 i) (x k) = ∏ k, P.weight (x k).1 (x k).2 := by
        refine prod_congr rfl fun k _ ↦ ?_
        simp [restricted]
      rw [this]; ring
    · intro r _ hr
      obtain ⟨k, hk⟩ : ∃ k, (x k).2 i ≠ r k := by
        by_contra h; push Not at h; exact hr (funext fun k ↦ (h k).symm)
      rw [prod_eq_zero (mem_univ k) (by simp [restricted, hk])]
      ring
    · simp
  simp_rw [group]
  calc ∑ z, ∑ r, G r z * ∑ x : Fin n → Ω × Profile S, (∏ k, restricted P i (r k) (x k)) * ind x z
      ≤ ∑ z, ∑ r, G r z * ((∏ k, ownMass P i (r k)) * e) :=
        sum_le_sum fun z _ ↦ sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (key r z) ((G r).nonneg z)
    _ = (∑ r : Fin n → S i, ∏ k, ownMass P i (r k)) * e := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_mul, show ∑ z, (G r) z = 1 from (G r).sum_one, one_mul]
    _ = e := by
        rw [← Fintype.prod_sum (fun _ ↦ ownMass P i), sum_ownMass]
        simp

end Simulated

end Tails
end PrivateForecast
end
