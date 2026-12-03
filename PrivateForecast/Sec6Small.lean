module

public import PrivateForecast.Sec6Tools
public import PrivateForecast.Realization

/-!
# Section 6.1: small perturbations (Corollary 6.1, first half; Remark 6.2)

For the perturbation `ν_ε` of Theorem 4.3 (`Realization.source`, `Realization.target`):

* `chi_source_target_le`: `χ²(ν_ε ‖ μ) = Σ (ν_ε - μ)²/μ ≤ K ε²` with
  `K = 2^m |𝓗|² / (1 - α)^m` (`chiConst`), because `|ν_ε - μ| ≤ ε |𝓗| / 2` pointwise and
  `μ ≥ (1 - α)^m / 2`.
* `marketCost_realization_le`: `R_n ≤ TV(μ^{⊗n}, ν_ε^{⊗n}) ≤ ½ √((1 + χ²)^n - 1)
  ≤ ½ √(exp(K n ε²) - 1)` for every `n`.
* `tendsto_marketCost_realization`: **Corollary 6.1, first half.** If `n ε_n² → 0` then
  `R_n → 0`.
* `remark_6_2`, `remark_6_2_sqrt`: **Remark 6.2.** If `n ε_n² → κ'` then eventually
  `R_n ≤ min{L, ½ √(e^{K κ'} - 1)} + δ` and `R_n ≤ min{L, C √κ'} + δ` with
  `C = √(2K)`, for every `δ > 0`.

The proof uses `TV ≤ ½ √χ²` (Cauchy–Schwarz) and the exact tensorization
`1 + χ²(ν^{⊗n} ‖ μ^{⊗n}) = (1 + χ²(ν ‖ μ))^n` in place of Pinsker's inequality and the
additivity of relative entropy.
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

namespace Realization

variable {m : ℕ} (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) (D : Finset (Fin m) → Prop)
  [DecidablePred D] (h0 : D ∅)

/-- The constant `K = 2^m |𝓗|² / (1 - α)^m` in `χ²(ν_ε ‖ μ) ≤ K ε²`. -/
def chiConst : ℝ := 2 ^ m * ((minimalOut D).card : ℝ) ^ 2 / (1 - α) ^ m

theorem chiConst_nonneg (hα1 : α < 1) : 0 ≤ chiConst (m := m) α D := by
  unfold chiConst
  have : 0 < 1 - α := by linarith
  positivity

theorem target_sub_source (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ)) (θ : Bool) (t : Fin m → Bool) :
    (target α hα hα1 D h0 ε hε0 hε).weight θ t - (source α hα hα1).weight θ t =
      ε * bsign θ * (∑ E ∈ minimalOut D, walsh E t) / 2 := by
  simp only [target, source, perturbed]
  ring

/-- `χ²(ν_ε ‖ μ) ≤ K ε²`. -/
theorem chi_source_target_le (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ)) :
    ∑ θ, ∑ t, ((target α hα hα1 D h0 ε hε0 hε).weight θ t - (source α hα hα1).weight θ t) ^ 2 /
      (source α hα hα1).weight θ t ≤ chiConst α D * ε ^ 2 := by
  have h1α : 0 < 1 - α := by linarith
  have hp0 : 0 < (1 - α) ^ m / 2 := by positivity
  set c : ℝ := ε * (minimalOut D).card
  have hterm : ∀ θ t, ((target α hα hα1 D h0 ε hε0 hε).weight θ t -
      (source α hα hα1).weight θ t) ^ 2 / (source α hα hα1).weight θ t ≤
        (c / 2) ^ 2 / ((1 - α) ^ m / 2) := by
    intro θ t
    rw [target_sub_source]
    refine div_le_div₀ (sq_nonneg _) ?_ hp0 ?_
    · have h := abs_perturbation_le ε hε0.le (minimalOut D) θ t
      rw [div_pow, div_pow]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    · show (1 - α) ^ m / 2 ≤ condLaw α θ t / 2
      exact div_le_div_of_nonneg_right (condLaw_ge α hα hα1 θ t) (by norm_num)
  calc _ ≤ ∑ _θ : Bool, ∑ _t : Fin m → Bool, (c / 2) ^ 2 / ((1 - α) ^ m / 2) :=
        sum_le_sum fun θ _ ↦ sum_le_sum fun t _ ↦ hterm θ t
    _ = chiConst α D * ε ^ 2 := by
        simp only [sum_const, card_univ, Fintype.card_bool, Fintype.card_pi, Fintype.card_fin,
          prod_const, nsmul_eq_mul, c, chiConst]
        field_simp
        push_cast
        ring

theorem chi_nonneg (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ)) :
    0 ≤ ∑ θ, ∑ t, ((target α hα hα1 D h0 ε hε0 hε).weight θ t -
      (source α hα hα1).weight θ t) ^ 2 / (source α hα hα1).weight θ t :=
  sum_nonneg fun θ _ ↦ sum_nonneg fun t _ ↦
    div_nonneg (sq_nonneg _) (source_pos α hα hα1 θ t).le

/-- **`R_n ≤ ½ √(exp(K n ε²) - 1)`** for the perturbation of Theorem 4.3, for every `n`. -/
theorem marketCost_realization_le [Nonempty (Fin m)] (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ)) (n : ℕ) :
    marketCost (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε) n ≤
      Real.sqrt (Real.exp (chiConst α D * (n * ε ^ 2)) - 1) / 2 := by
  have h := marketCost_le_chi (S := fun _ : Fin m ↦ Bool) (source α hα hα1)
    (target α hα hα1 D h0 ε hε0 hε) (source_prior_eq_target_prior α hα hα1 D h0 ε hε0 hε)
    (source_pos α hα hα1) n
  rw [sum_sq_div_eq _ _ (source_pos α hα hα1)] at h
  refine h.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num))
  have hχ := chi_source_target_le α hα hα1 D h0 ε hε0 hε
  have hχ0 := chi_nonneg α hα hα1 D h0 ε hε0 hε
  have hK := chiConst_nonneg (m := m) α D hα1
  have hKε : 0 ≤ chiConst α D * ε ^ 2 := by positivity
  have : (1 + ∑ θ, ∑ t, ((target α hα hα1 D h0 ε hε0 hε).weight θ t -
      (source α hα hα1).weight θ t) ^ 2 / (source α hα hα1).weight θ t) ^ n ≤
      Real.exp (chiConst α D * (n * ε ^ 2)) := by
    have hexp := Real.add_one_le_exp (chiConst α D * ε ^ 2)
    calc _ ≤ (1 + chiConst α D * ε ^ 2) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
      _ ≤ Real.exp (chiConst α D * ε ^ 2) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith) n
      _ = Real.exp (chiConst α D * (n * ε ^ 2)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  linarith

theorem marketCost_nonneg' {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (n : ℕ) :
    0 ≤ marketCost P Q n :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- **Corollary 6.1, first half.** If `n ε_n² → 0` then
`R_n = R(μ^{⊗n}, ν_{ε_n}^{⊗n}) → 0`. Only `∅ ∈ 𝒟` (needed to define `ν_ε`) is used. -/
theorem tendsto_marketCost_realization [Nonempty (Fin m)] (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n)
    (hε : ∀ n, ε n < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ marketCost (source α hα hα1)
      (target α hα hα1 D h0 (ε n) (hε0 n) (hε n)) n) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.exp (chiConst α D * (n * ε n ^ 2)) - 1) / 2)
      atTop (𝓝 (Real.sqrt (Real.exp (chiConst α D * 0) - 1) / 2)) :=
    ((Real.continuous_sqrt.tendsto _).comp
      (((Real.continuous_exp.tendsto _).comp (hlim.const_mul _)).sub_const 1)).div_const 2
  simp only [mul_zero, Real.exp_zero, sub_self, Real.sqrt_zero, zero_div] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n ↦ marketCost_nonneg' _ _ n)
    (fun n ↦ marketCost_realization_le α hα hα1 D h0 (ε n) (hε0 n) (hε n) n)

/-- `R_n ≤ L(μ, ν_ε) ≤ 1` (Theorem 3.2). -/
theorem marketCost_realization_le_limit [Nonempty (Fin m)] (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ)) (n : ℕ) :
    marketCost (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε) n ≤
      limitValue (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε) := by
  have h := marketCost_le (S := fun _ : Fin m ↦ Bool) (T := fun _ : Fin m ↦ Bool)
    (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε)
    (source_prior_eq_target_prior α hα hα1 D h0 ε hε0 hε) n
  have hL := limitValue_nonneg (S := fun _ : Fin m ↦ Bool) (T := fun _ : Fin m ↦ Bool)
    (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε)
  have : 0 ≤ 1 / (maxCard (fun _ : Fin m ↦ Bool) : ℝ) ^ n := by positivity
  nlinarith

theorem limitValue_le_one' {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
    {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) : limitValue P Q ≤ 1 := by
  unfold limitValue; linarith [coverValue_nonneg (𝒞 := Compatible P Q)]

/-- **Remark 6.2.** If `n ε_n² → κ'` and `L` bounds `L(μ, ν_{ε_n})` (by Theorem 4.3 this is
`L(𝒟)` for every `n`), then for every `δ > 0`, eventually
`R_n ≤ min{L, ½ √(e^{K κ'} - 1)} + δ`. -/
theorem remark_6_2 [Nonempty (Fin m)] (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n)
    (hε : ∀ n, ε n < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ)) {κ : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 κ)) {L : ℝ}
    (hL : ∀ n, limitValue (source α hα hα1) (target α hα hα1 D h0 (ε n) (hε0 n) (hε n)) ≤ L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, marketCost (source α hα hα1)
      (target α hα hα1 D h0 (ε n) (hε0 n) (hε n)) n ≤
        min L (Real.sqrt (Real.exp (chiConst α D * κ) - 1) / 2) + δ := by
  have hup : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.exp (chiConst α D * (n * ε n ^ 2)) - 1) / 2)
      atTop (𝓝 (Real.sqrt (Real.exp (chiConst α D * κ) - 1) / 2)) :=
    ((Real.continuous_sqrt.tendsto _).comp
      (((Real.continuous_exp.tendsto _).comp (hlim.const_mul _)).sub_const 1)).div_const 2
  filter_upwards [(tendsto_order.1 hup).2 _ (lt_add_of_pos_right _ hδ)] with n hn
  have h1 := marketCost_realization_le α hα hα1 D h0 (ε n) (hε0 n) (hε n) n
  have h2 := (marketCost_realization_le_limit α hα hα1 D h0 (ε n) (hε0 n) (hε n) n).trans (hL n)
  rcases min_cases L (Real.sqrt (Real.exp (chiConst α D * κ) - 1) / 2) with h | h <;>
    rw [h.1] <;> linarith

/-- **Remark 6.2 in the form `min{L, C √κ'}`**, with `C = √(2K)` depending only on `𝒟`
(through `|𝓗|`), `m` and `α`. -/
theorem remark_6_2_sqrt [Nonempty (Fin m)] (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n)
    (hε : ∀ n, ε n < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ)) {κ : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 κ)) {L : ℝ}
    (hL : ∀ n, limitValue (source α hα hα1) (target α hα hα1 D h0 (ε n) (hε0 n) (hε n)) ≤ L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, marketCost (source α hα hα1)
      (target α hα hα1 D h0 (ε n) (hε0 n) (hε n)) n ≤
        min L (Real.sqrt (2 * chiConst α D) * Real.sqrt κ) + δ := by
  have hκ : 0 ≤ κ := ge_of_tendsto' hlim fun n ↦ by positivity
  have hK := chiConst_nonneg (m := m) α D hα1
  by_cases hsmall : chiConst α D * κ ≤ 1
  · have hb : Real.sqrt (Real.exp (chiConst α D * κ) - 1) / 2 ≤
        Real.sqrt (2 * chiConst α D) * Real.sqrt κ := by
      have he : Real.exp (chiConst α D * κ) - 1 ≤ 2 * (chiConst α D * κ) := by
        have := Real.abs_exp_sub_one_le (x := chiConst α D * κ)
          (by rw [abs_of_nonneg (by positivity)]; exact hsmall)
        rw [abs_of_nonneg (by positivity : 0 ≤ chiConst α D * κ)] at this
        exact (le_abs_self _).trans this
      rw [← Real.sqrt_mul (by positivity)]
      have h1 := Real.sqrt_le_sqrt he
      have h2 := Real.sqrt_nonneg (2 * chiConst α D * κ)
      rw [← mul_assoc] at h1
      linarith
    filter_upwards [remark_6_2 α hα hα1 D h0 ε hε0 hε hlim hL hδ] with n hn
    have := min_le_min_left L hb
    linarith
  · push Not at hsmall
    have hC : 1 ≤ Real.sqrt (2 * chiConst α D) * Real.sqrt κ := by
      rw [← Real.sqrt_mul (by positivity)]
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    refine Eventually.of_forall fun n ↦ ?_
    have h2 := (marketCost_realization_le_limit α hα hα1 D h0 (ε n) (hε0 n) (hε n) n)
    have h3 := limitValue_le_one' (S := fun _ : Fin m ↦ Bool) (T := fun _ : Fin m ↦ Bool)
      (source α hα hα1) (target α hα hα1 D h0 (ε n) (hε0 n) (hε n))
    have h4 := hL n
    rcases min_cases L (Real.sqrt (2 * chiConst α D) * Real.sqrt κ) with h | h <;>
      rw [h.1] <;> linarith

end Realization
end PrivateForecast
end
