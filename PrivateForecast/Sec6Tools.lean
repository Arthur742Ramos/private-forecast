module

public import PrivateForecast.LeadingExample
public import PrivateForecast.Limit
public import PrivateForecast.Transfer

/-!
# Section 6: general tools

* `idLawSix`: the identity kernel.
* `simError_le_agree`: with identity kernels, a player's simulation error is at most the
  probability that its new signal differs from its original signal.
* `maxCoupling`: the coupling that couples the two blocks maximally given the state; it gives
  `η(μ, ν) ≤ TV(μ, ν)` (`eta_le_tv`) when the two structures have the same signal spaces.
* `tv_le_chi`: `TV(p, q) ≤ ½ √(χ²(q ‖ p))` (Cauchy–Schwarz), with `χ² = Σ q²/p - 1`.
* `sum_sq_div_power`: `Σ (ν^{⊗n})² / μ^{⊗n} = (Σ ν² / μ)^n`.
* `marketCost_le_chi`: `R_n ≤ ½ √((1 + χ²(ν ‖ μ))^n - 1)` for `μ` of full support.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

/-- The identity kernel. -/
def idLawSix {X : Type} [Fintype X] [DecidableEq X] (r : X) : Law X where
  weight z := if r = z then 1 else 0
  nonneg z := by split_ifs <;> norm_num
  sum_one := by simp [mass]

theorem sum_abs_ind {X : Type} [Fintype X] [DecidableEq X] (a b : X) :
    ∑ z, |(if a = z then (1 : ℝ) else 0) - (if b = z then 1 else 0)| =
      if a = b then 0 else 2 := by
  by_cases h : a = b
  · subst h; simp
  · have hz : ∀ z, |(if a = z then (1 : ℝ) else 0) - (if b = z then 1 else 0)| =
        (if a = z then 1 else 0) + (if b = z then 1 else 0) := by
      intro z
      by_cases ha : a = z <;> by_cases hb : b = z
      · exact absurd (ha.trans hb.symm) h
      all_goals simp [ha, hb]
    rw [Finset.sum_congr rfl (fun z _ ↦ hz z), Finset.sum_add_distrib]
    simp [h]
    norm_num

section Agree
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S : I → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  {P Q : Information Ω (Profile S)}

/-- Probability under the coupling that player `i`'s new signal equals its original one. -/
def agree (C : Coupling P Q) (i : I) : ℝ :=
  ∑ ω, ∑ s, ∑ t, if t i = s i then C.weight ω s t else 0

/-- With the identity kernel, the simulation error of player `i` is at most the probability
that its new signal differs from its original one. -/
theorem simError_le_agree (C : Coupling P Q) (i : I) :
    simError C i idLawSix ≤ 1 - agree C i := by
  rw [simError_eq]
  have key : ∀ ω s, ∑ z, |(∑ t, if t i = z then C.weight ω s t else 0) -
      (idLawSix (s i)) z * P.weight ω s| ≤
        2 * (P.weight ω s - ∑ t, if t i = s i then C.weight ω s t else 0) := by
    intro ω s
    have e : ∀ z, (∑ t, if t i = z then C.weight ω s t else 0) -
        (idLawSix (s i)) z * P.weight ω s =
        ∑ t, C.weight ω s t * ((if t i = z then 1 else 0) - (if s i = z then 1 else 0)) := by
      intro z
      rw [← C.left ω s]
      simp only [idLawSix, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      congr 1
      by_cases h : s i = z
      · simp [h]
      · simp [h]
    calc ∑ z, |(∑ t, if t i = z then C.weight ω s t else 0) -
          (idLawSix (s i)) z * P.weight ω s|
        ≤ ∑ z, ∑ t, C.weight ω s t *
            |(if t i = z then (1 : ℝ) else 0) - (if s i = z then 1 else 0)| := by
          refine sum_le_sum fun z _ ↦ ?_
          rw [e]
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun t _ ↦ ?_))
          rw [abs_mul, abs_of_nonneg (C.nonneg _ _ _)]
      _ = ∑ t, C.weight ω s t * (if t i = s i then 0 else 2) := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.mul_sum, sum_abs_ind]
      _ = 2 * (P.weight ω s - ∑ t, if t i = s i then C.weight ω s t else 0) := by
          rw [← C.left ω s, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine sum_congr rfl fun t _ ↦ ?_
          split_ifs <;> ring
  have hsum := sum_le_sum fun ω (_ : ω ∈ univ) ↦ sum_le_sum fun s (_ : s ∈ univ) ↦ key ω s
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, P.total] at hsum
  unfold agree
  linarith

/-- Any coupling with agreement probability at least `a` for every player bounds `η`. -/
theorem eta_le_of_agree (C : Coupling P Q) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ i, 1 - agree C i ≤ v) : eta P Q ≤ v :=
  IndependentProduct.eta_le_feasible _ _ hv C (fun _ ↦ idLawSix)
    (fun i ↦ (simError_le_agree C i).trans (h i))

end Agree

/-! ## The maximal coupling given the state -/

section Maximal
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S : I → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

theorem two_mul_min (a b : ℝ) : 2 * min a b = a + b - |a - b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

variable (P Q : Information Ω (Profile S))

/-- The overlap `min(μ, ν)`. -/
def overlap (ω : Ω) (s : Profile S) : ℝ := min (P.weight ω s) (Q.weight ω s)

/-- Excess mass of `μ` in state `ω`. -/
def excess (ω : Ω) : ℝ := ∑ s, (P.weight ω s - overlap P Q ω s)

/-- Normalized excess of `ν`. -/
def excessLaw (ω : Ω) (t : Profile S) : ℝ :=
  if excess P Q ω = 0 then 0 else (Q.weight ω t - overlap P Q ω t) / excess P Q ω

theorem overlap_le_left (ω s) : overlap P Q ω s ≤ P.weight ω s := min_le_left _ _
theorem overlap_le_right (ω s) : overlap P Q ω s ≤ Q.weight ω s := min_le_right _ _

theorem excess_nonneg (ω) : 0 ≤ excess P Q ω :=
  sum_nonneg fun s _ ↦ sub_nonneg.mpr (overlap_le_left P Q ω s)

variable {P Q}

theorem excess_right (hprior : P.prior = Q.prior) (ω : Ω) :
    ∑ t, (Q.weight ω t - overlap P Q ω t) = excess P Q ω := by
  have h := congrFun hprior ω
  simp only [Information.prior, mass] at h
  unfold excess
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h]

theorem excessLaw_nonneg (ω t) : 0 ≤ excessLaw P Q ω t := by
  unfold excessLaw
  split_ifs
  · rfl
  · exact div_nonneg (sub_nonneg.mpr (overlap_le_right P Q ω t)) (excess_nonneg P Q ω)

/-- The coupling that keeps the overlap `min(μ, ν)` on the diagonal and couples the excess
masses independently, state by state. -/
def maxCoupling (hprior : P.prior = Q.prior) : Coupling P Q where
  weight ω s t := (if s = t then overlap P Q ω s else 0) +
    (P.weight ω s - overlap P Q ω s) * excessLaw P Q ω t
  nonneg ω s t := by
    have h1 : 0 ≤ overlap P Q ω s := le_min (P.nonneg _ _) (Q.nonneg _ _)
    have h2 := sub_nonneg.mpr (overlap_le_left P Q ω s)
    have h3 := excessLaw_nonneg (P := P) (Q := Q) ω t
    split_ifs <;> positivity
  left ω s := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (mem_univ _), ← Finset.mul_sum]
    by_cases hz : excess P Q ω = 0
    · have : P.weight ω s - overlap P Q ω s = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun s _ ↦ sub_nonneg.mpr (overlap_le_left P Q ω s))).mp
          hz s (mem_univ _)
      rw [this]; linarith
    · have : ∑ t, excessLaw P Q ω t = 1 := by
        simp only [excessLaw, hz, if_false, ← Finset.sum_div, excess_right hprior]
        exact div_self hz
      rw [this]; ring
  right ω t := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (mem_univ _), ← Finset.sum_mul]
    change overlap P Q ω t + excess P Q ω * excessLaw P Q ω t = _
    by_cases hz : excess P Q ω = 0
    · have : Q.weight ω t - overlap P Q ω t = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun s _ ↦ sub_nonneg.mpr (overlap_le_right P Q ω s))).mp
          ((excess_right hprior ω).trans hz) t (mem_univ _)
      rw [hz]; linarith
    · simp only [excessLaw, hz, if_false]
      field_simp
      ring

theorem sum_overlap :
    ∑ ω, ∑ s, overlap P Q ω s =
      1 - tv (fun x : Ω × Profile S ↦ P.weight x.1 x.2) (fun x ↦ Q.weight x.1 x.2) := by
  unfold tv
  rw [Fintype.sum_prod_type]
  have h : ∀ ω s, overlap P Q ω s =
      (P.weight ω s + Q.weight ω s - |P.weight ω s - Q.weight ω s|) / 2 := by
    intro ω s
    unfold overlap
    linarith [two_mul_min (P.weight ω s) (Q.weight ω s)]
  simp_rw [h, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, P.total,
    Q.total]
  ring

theorem one_sub_agree_maxCoupling_le (hprior : P.prior = Q.prior) (i : I) :
    1 - agree (maxCoupling hprior) i ≤
      tv (fun x : Ω × Profile S ↦ P.weight x.1 x.2) (fun x ↦ Q.weight x.1 x.2) := by
  have h : ∑ ω, ∑ s, overlap P Q ω s ≤ agree (maxCoupling hprior) i := by
    unfold agree
    refine sum_le_sum fun ω _ ↦ sum_le_sum fun s _ ↦ ?_
    calc overlap P Q ω s = ∑ t, if t i = s i then
          (if s = t then overlap P Q ω s else 0) else 0 := by
          rw [Finset.sum_eq_single s]
          · simp
          · intro t _ ht
            simp [Ne.symm ht]
          · simp
      _ ≤ _ := by
          refine sum_le_sum fun t _ ↦ ?_
          split_ifs with h1 h2
          · have := mul_nonneg (sub_nonneg.mpr (overlap_le_left P Q ω s))
              (excessLaw_nonneg (P := P) (Q := Q) ω t)
            show _ ≤ (if s = t then _ else _) + _
            rw [if_pos h2]
            linarith
          · exact (maxCoupling hprior).nonneg ω s t
          · rfl
  rw [sum_overlap] at h
  linarith

/-- `η(μ, ν) ≤ TV(μ, ν)` when the two structures have the same signal spaces and prior. -/
theorem eta_le_tv (hprior : P.prior = Q.prior) :
    eta P Q ≤ tv (fun x : Ω × Profile S ↦ P.weight x.1 x.2) (fun x ↦ Q.weight x.1 x.2) :=
  eta_le_of_agree (maxCoupling hprior) (tv_nonneg _ _)
    (one_sub_agree_maxCoupling_le hprior)

end Maximal

/-! ## Total variation and the χ² divergence -/

section Chi
variable {X : Type*} [Fintype X]

/-- `TV(p, q) ≤ ½ √(Σ q²/p - 1)` for a law `p` of full support and a law `q`. -/
theorem tv_le_chi (p q : X → ℝ) (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (hq1 : ∑ x, q x = 1) : tv p q ≤ Real.sqrt (∑ x, q x ^ 2 / p x - 1) / 2 := by
  unfold tv
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x ↦ Real.sqrt (p x))
    (fun x ↦ |p x - q x| / Real.sqrt (p x))
  have e1 : ∀ x, Real.sqrt (p x) * (|p x - q x| / Real.sqrt (p x)) = |p x - q x| := by
    intro x
    have : 0 < Real.sqrt (p x) := Real.sqrt_pos.mpr (hp x)
    field_simp
  have e2 : ∀ x, Real.sqrt (p x) ^ 2 = p x := fun x ↦ Real.sq_sqrt (hp x).le
  have e3 : ∀ x, (|p x - q x| / Real.sqrt (p x)) ^ 2 = p x - 2 * q x + q x ^ 2 / p x := by
    intro x
    rw [div_pow, sq_abs, e2]
    have := (hp x).ne'
    field_simp
    ring
  simp only [e1, e2, e3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hp1, hq1] at hcs
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  linarith

end Chi

section Power
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S : I → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- `Σ (ν^{⊗n})² / μ^{⊗n} = (Σ ν²/μ)^n`. -/
theorem sum_sq_div_power (P Q : Information Ω (Profile S)) (n : ℕ) :
    ∑ θ, ∑ s, (power Q n).weight θ s ^ 2 / (power P n).weight θ s =
      (∑ ω, ∑ s, Q.weight ω s ^ 2 / P.weight ω s) ^ n := by
  have h : ∀ θ s, (power Q n).weight θ s ^ 2 / (power P n).weight θ s =
      ∏ k, (fun _ ω s ↦ Q.weight ω s ^ 2 / P.weight ω s) k (θ k) (market s k) := by
    intro θ s
    simp only [power, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  simp_rw [h]
  have := sum_power_eq (S := S) (fun (_ : Fin n) ω s ↦ Q.weight ω s ^ 2 / P.weight ω s)
  rw [this]
  simp

theorem power_pos {P : Information Ω (Profile S)} (hpos : ∀ ω s, 0 < P.weight ω s) (n : ℕ)
    (θ : Fin n → Ω) (s : Profile (fun i ↦ Fin n → S i)) : 0 < (power P n).weight θ s := by
  show 0 < ∏ k, P.weight (θ k) (market s k)
  exact prod_pos fun k _ ↦ hpos _ _

/-- **`R_n ≤ TV ≤ ½ √(χ²)`.** For structures with the same signal spaces and prior, and
`μ` of full support, `R_n ≤ ½ √((Σ ν²/μ)^n - 1) = ½ √((1 + χ²(ν‖μ))^n - 1)`. -/
theorem marketCost_le_chi [Nonempty I] [∀ i, Nonempty (S i)]
    (P Q : Information Ω (Profile S)) (hprior : P.prior = Q.prior)
    (hpos : ∀ ω s, 0 < P.weight ω s) (n : ℕ) :
    marketCost P Q n ≤
      Real.sqrt ((∑ ω, ∑ s, Q.weight ω s ^ 2 / P.weight ω s) ^ n - 1) / 2 := by
  unfold marketCost cost
  rw [operational_eq_statistical _ _ (power_prior_eq hprior n)]
  have h1 := eta_le_tv (power_prior_eq hprior n)
  have h2 := tv_le_chi
    (fun x : (Fin n → Ω) × Profile (fun i ↦ Fin n → S i) ↦ (power P n).weight x.1 x.2)
    (fun x ↦ (power Q n).weight x.1 x.2) (fun x ↦ power_pos hpos n x.1 x.2)
    (by rw [Fintype.sum_prod_type]; exact (power P n).total)
    (by rw [Fintype.sum_prod_type]; exact (power Q n).total)
  have h3 : ∑ x : (Fin n → Ω) × Profile (fun i ↦ Fin n → S i),
      (power Q n).weight x.1 x.2 ^ 2 / (power P n).weight x.1 x.2 =
      (∑ ω, ∑ s, Q.weight ω s ^ 2 / P.weight ω s) ^ n := by
    rw [Fintype.sum_prod_type, sum_sq_div_power]
  rw [h3] at h2
  exact h1.trans h2

/-- `Σ ν²/μ = 1 + Σ (ν - μ)²/μ` for laws with `μ` of full support. -/
theorem sum_sq_div_eq (P Q : Information Ω (Profile S)) (hpos : ∀ ω s, 0 < P.weight ω s) :
    ∑ ω, ∑ s, Q.weight ω s ^ 2 / P.weight ω s =
      1 + ∑ ω, ∑ s, (Q.weight ω s - P.weight ω s) ^ 2 / P.weight ω s := by
  have h : ∀ ω s, (Q.weight ω s - P.weight ω s) ^ 2 / P.weight ω s =
      Q.weight ω s ^ 2 / P.weight ω s - 2 * Q.weight ω s + P.weight ω s := by
    intro ω s
    have := (hpos ω s).ne'
    field_simp
    ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.total,
    Q.total]
  ring

end Power
end PrivateForecast
end
