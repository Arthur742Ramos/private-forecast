module

public import Mathlib

/-!
# Hoeffding's inequality with finite weights

Measure-free statements of Hoeffding's inequality for independent coordinates with finitely
supported laws, used for the universal contract of Proposition 5.2 of *Private forecasts
across independent markets*. Coordinate `k` takes values in a finite type `X k` with law
`p k`; the joint law of `x : (k : ι) → X k` is the product weight `∏ k, p k (x k)`.

* `hoeffding_lemma_finite`: Hoeffding's lemma `𝔼 exp(λ (f - 𝔼 f)) ≤ exp(λ² (b - a)² / 8)`,
  derived from Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`.
* `hoeffding_finite`, `hoeffding_finite_abs`: one- and two-sided Hoeffding inequalities
  (`hoeffding_finite'`, `hoeffding_finite_abs'`: all coordinates in the same type).
* `hoeffding_average`, `hoeffding_average_lower`: the corollary for averages of
  `[0,1]`-valued coordinates, `exp(-2 n ξ²)`.
-/

@[expose] public section


open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

noncomputable section
namespace PrivateForecast

section Weighted
variable {Y : Type*} [Fintype Y]

/-- The finite measure with weights `p`. -/
def weightMeasure [MeasurableSpace Y] (p : Y → ℝ) : Measure Y :=
  ∑ y, ENNReal.ofReal (p y) • Measure.dirac y

lemma integral_weightMeasure [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (g : Y → ℝ) :
    ∫ y, g y ∂(weightMeasure p) = ∑ y, p y * g y := by
  unfold weightMeasure
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp y), smul_eq_mul]
  · intro y _
    exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- **Hoeffding's lemma** for finitely supported weights. -/
theorem hoeffding_lemma_finite (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (f : Y → ℝ) {a b : ℝ} (hf : ∀ y, f y ∈ Set.Icc a b) (l : ℝ) :
    ∑ y, p y * Real.exp (l * (f y - ∑ z, p z * f z)) ≤ Real.exp (l ^ 2 * (b - a) ^ 2 / 8) := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (weightMeasure p) := by
    constructor
    unfold weightMeasure
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hp y), hp1, ENNReal.ofReal_one]
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := weightMeasure p) (X := f)
    (measurable_of_countable f).aemeasurable (ae_of_all _ hf)).mgf_le l
  rw [mgf, integral_weightMeasure p hp, integral_weightMeasure p hp] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  push_cast
  rw [Real.norm_eq_abs, div_pow, sq_abs]
  ring

end Weighted

section Product
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ k, Fintype (X k)]

/-- Moment generating function bound for a sum of independent bounded coordinates. -/
theorem mgf_prod_le (p : ∀ k, X k → ℝ) (hp : ∀ k y, 0 ≤ p k y) (hp1 : ∀ k, ∑ y, p k y = 1)
    (f : ∀ k, X k → ℝ) (a b : ι → ℝ) (hf : ∀ k y, f k y ∈ Set.Icc (a k) (b k)) (l : ℝ) :
    ∑ x : (k : ι) → X k, (∏ k, p k (x k)) *
        Real.exp (l * ∑ k, (f k (x k) - ∑ y, p k y * f k y)) ≤
      Real.exp (l ^ 2 * (∑ k, (b k - a k) ^ 2) / 8) := by
  have h1 : ∀ x : (k : ι) → X k, (∏ k, p k (x k)) *
        Real.exp (l * ∑ k, (f k (x k) - ∑ y, p k y * f k y)) =
      ∏ k, (p k (x k) * Real.exp (l * (f k (x k) - ∑ y, p k y * f k y))) := by
    intro x
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun k y ↦ p k y * Real.exp (l * (f k y - ∑ z, p k z * f k z)))]
  have h2 : Real.exp (l ^ 2 * (∑ k, (b k - a k) ^ 2) / 8) =
      ∏ k, Real.exp (l ^ 2 * (b k - a k) ^ 2 / 8) := by
    rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum, Finset.sum_div]
  rw [h2]
  refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦
    hoeffding_lemma_finite (p k) (hp k) (hp1 k) (f k) (hf k) l)
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hp k y) (Real.exp_pos _).le

/-- **Hoeffding's inequality** (one-sided) for independent coordinates with finite
weights: if `x k` are independent with laws `p k` and `f k (x k) ∈ [a k, b k]`, then
`Pr(∑ₖ (f k (x k) - 𝔼 f k) ≥ t) ≤ exp(-2 t² / ∑ₖ (b k - a k)²)`. -/
theorem hoeffding_finite (p : ∀ k, X k → ℝ) (hp : ∀ k y, 0 ≤ p k y)
    (hp1 : ∀ k, ∑ y, p k y = 1)
    (f : ∀ k, X k → ℝ) (a b : ι → ℝ) (hf : ∀ k y, f k y ∈ Set.Icc (a k) (b k))
    (hD : 0 < ∑ k, (b k - a k) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x : (k : ι) → X k, (∏ k, p k (x k)) *
        (if t ≤ ∑ k, (f k (x k) - ∑ y, p k y * f k y) then 1 else 0) ≤
      Real.exp (-2 * t ^ 2 / ∑ k, (b k - a k) ^ 2) := by
  set D := ∑ k, (b k - a k) ^ 2
  set l := 4 * t / D with hl
  have hl0 : 0 ≤ l := by positivity
  calc _ ≤ ∑ x : (k : ι) → X k, (∏ k, p k (x k)) *
        (Real.exp (-(l * t)) * Real.exp (l * ∑ k, (f k (x k) - ∑ y, p k y * f k y))) := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun k _ ↦ hp k _)
        rw [← Real.exp_add]
        split_ifs with h
        · exact Real.one_le_exp (by nlinarith)
        · exact (Real.exp_pos _).le
    _ = Real.exp (-(l * t)) * ∑ x : (k : ι) → X k, (∏ k, p k (x k)) *
        Real.exp (l * ∑ k, (f k (x k) - ∑ y, p k y * f k y)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
    _ ≤ Real.exp (-(l * t)) * Real.exp (l ^ 2 * D / 8) :=
        mul_le_mul_of_nonneg_left (mgf_prod_le p hp hp1 f a b hf l) (Real.exp_pos _).le
    _ = Real.exp (-2 * t ^ 2 / D) := by
        rw [← Real.exp_add]; congr 1; rw [hl]; field_simp; ring

/-- **Hoeffding's inequality** (two-sided) for independent coordinates with finite
weights: `Pr(|∑ₖ (f k (x k) - 𝔼 f k)| ≥ t) ≤ 2 exp(-2 t² / ∑ₖ (b k - a k)²)`. -/
theorem hoeffding_finite_abs (p : ∀ k, X k → ℝ) (hp : ∀ k y, 0 ≤ p k y)
    (hp1 : ∀ k, ∑ y, p k y = 1)
    (f : ∀ k, X k → ℝ) (a b : ι → ℝ) (hf : ∀ k y, f k y ∈ Set.Icc (a k) (b k))
    (hD : 0 < ∑ k, (b k - a k) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x : (k : ι) → X k, (∏ k, p k (x k)) *
        (if t ≤ |∑ k, (f k (x k) - ∑ y, p k y * f k y)| then 1 else 0) ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ k, (b k - a k) ^ 2) := by
  have hD' : ∑ k, (-a k - -b k) ^ 2 = ∑ k, (b k - a k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have hneg := hoeffding_finite p hp hp1 (fun k y ↦ -f k y) (fun k ↦ -b k) (fun k ↦ -a k)
    (fun k y ↦ ⟨neg_le_neg (hf k y).2, neg_le_neg (hf k y).1⟩)
    (by rw [hD']; exact hD) ht
  have hpos := hoeffding_finite p hp hp1 f a b hf hD ht
  rw [hD'] at hneg
  rw [two_mul]
  refine le_trans ?_ (add_le_add hpos hneg)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ ↦ hp k _)
  have hs : ∑ k, (-f k (x k) - ∑ y, p k y * -f k y) =
      -∑ k, (f k (x k) - ∑ y, p k y * f k y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_neg, Finset.sum_neg_distrib]; ring
  rw [hs]
  set S := ∑ k, (f k (x k) - ∑ y, p k y * f k y)
  rcases le_total 0 S with h | h
  · rw [abs_of_nonneg h]; split_ifs <;> norm_num
  · rw [abs_of_nonpos h]; split_ifs <;> norm_num

end Product

section NonDependent
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [Fintype X]

/-- Non-dependent version of `hoeffding_finite`: all coordinates take values in `X`. -/
theorem hoeffding_finite' (p : ι → X → ℝ) (hp : ∀ k y, 0 ≤ p k y)
    (hp1 : ∀ k, ∑ y, p k y = 1)
    (f : ι → X → ℝ) (a b : ι → ℝ) (hf : ∀ k y, f k y ∈ Set.Icc (a k) (b k))
    (hD : 0 < ∑ k, (b k - a k) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x : ι → X, (∏ k, p k (x k)) *
        (if t ≤ ∑ k, (f k (x k) - ∑ y, p k y * f k y) then 1 else 0) ≤
      Real.exp (-2 * t ^ 2 / ∑ k, (b k - a k) ^ 2) :=
  hoeffding_finite (X := fun _ ↦ X) p hp hp1 f a b hf hD ht

/-- Non-dependent version of `hoeffding_finite_abs`. -/
theorem hoeffding_finite_abs' (p : ι → X → ℝ) (hp : ∀ k y, 0 ≤ p k y)
    (hp1 : ∀ k, ∑ y, p k y = 1)
    (f : ι → X → ℝ) (a b : ι → ℝ) (hf : ∀ k y, f k y ∈ Set.Icc (a k) (b k))
    (hD : 0 < ∑ k, (b k - a k) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x : ι → X, (∏ k, p k (x k)) *
        (if t ≤ |∑ k, (f k (x k) - ∑ y, p k y * f k y)| then 1 else 0) ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ k, (b k - a k) ^ 2) :=
  hoeffding_finite_abs (X := fun _ ↦ X) p hp hp1 f a b hf hD ht

end NonDependent

section Average
variable {n : ℕ} {X : Fin n → Type*} [∀ k, Fintype (X k)]

/-- Hoeffding's inequality for averages of `[0,1]`-valued independent coordinates:
`Pr((1/n) ∑ₖ (f k (x k) - 𝔼 f k) ≥ ξ) ≤ exp(-2 n ξ²)`. -/
theorem hoeffding_average (hn : 0 < n) (p : ∀ k, X k → ℝ) (hp : ∀ k y, 0 ≤ p k y)
    (hp1 : ∀ k, ∑ y, p k y = 1)
    (f : ∀ k, X k → ℝ) (hf : ∀ k y, f k y ∈ Set.Icc (0 : ℝ) 1) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∑ x : (k : Fin n) → X k, (∏ k, p k (x k)) *
        (if ξ ≤ (1 / n : ℝ) * ∑ k, (f k (x k) - ∑ y, p k y * f k y) then 1 else 0) ≤
      Real.exp (-2 * n * ξ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := hoeffding_finite p hp hp1 f (fun _ ↦ 0) (fun _ ↦ 1) hf
    (by simp [hn]) (t := n * ξ) (by positivity)
  have hD : ∑ _k : Fin n, ((1 : ℝ) - 0) ^ 2 = (n : ℝ) := by simp
  rw [hD] at h
  have he : -2 * ((n : ℝ) * ξ) ^ 2 / n = -2 * n * ξ ^ 2 := by field_simp
  rw [he] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)) h
  congr 1
  congr 1
  apply propext
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hn', mul_comm]

/-- Lower-tail version of `hoeffding_average`:
`Pr((1/n) ∑ₖ (f k (x k) - 𝔼 f k) ≤ -ξ) ≤ exp(-2 n ξ²)`. -/
theorem hoeffding_average_lower (hn : 0 < n) (p : ∀ k, X k → ℝ) (hp : ∀ k y, 0 ≤ p k y)
    (hp1 : ∀ k, ∑ y, p k y = 1)
    (f : ∀ k, X k → ℝ) (hf : ∀ k y, f k y ∈ Set.Icc (0 : ℝ) 1) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∑ x : (k : Fin n) → X k, (∏ k, p k (x k)) *
        (if (1 / n : ℝ) * ∑ k, (f k (x k) - ∑ y, p k y * f k y) ≤ -ξ then 1 else 0) ≤
      Real.exp (-2 * n * ξ ^ 2) := by
  have h := hoeffding_average hn p hp hp1 (fun k y ↦ 1 - f k y)
    (fun k y ↦ ⟨by linarith [(hf k y).2], by linarith [(hf k y).1]⟩) hξ
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)) h
  congr 1
  congr 1
  apply propext
  have hs : ∑ k, (1 - f k (x k) - ∑ y, p k y * (1 - f k y)) =
      -∑ k, (f k (x k) - ∑ y, p k y * f k y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp1 k]; ring
  rw [hs, mul_neg]
  constructor <;> intro h <;> linarith

end Average
end PrivateForecast
