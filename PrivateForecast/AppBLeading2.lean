module

public import PrivateForecast.AppBLeading2Data
public import PrivateForecast.UpperBound

/-!
# Appendix B: Example 3.5 with two markets (`R₂ = 39/206`)

`marketCost privateForecasts commonForecast 2 = 39/206` (Table 2), `marketCost_leading_two`.
The certificate tables and their finite checks (by kernel evaluation in `ℚ`) are in
`PrivateForecast/AppBLeading2Data.lean`; here they are cast to `ℝ`:

* upper bound: the coupling `optC2` and the kernels `kern2` (each firm keeps its forecast vector
  with probability `1361/2060`, changes one market with probability `309/2060` each and both
  with probability `81/2060`) have simulation error `39/206` for both firms;
* lower bound: the dual certificate of `le_eta_of_certificate`.
-/

@[expose] public section


open scoped BigOperators
open Finset

namespace PrivateForecast
namespace AppB2
open QIS

noncomputable section

/-- `μ^{⊗2}`: two independent markets of Example 3.5, private forecasts. -/
abbrev μ2 := power privateForecasts 2
/-- `ν^{⊗2}`: two independent markets of Example 3.5, common forecasts. -/
abbrev ν2 := power commonForecast 2

theorem acc_cast (θ b : Bool) : acc θ b = ((qacc θ b : ℚ) : ℝ) := by
  unfold acc qacc; split_ifs <;> norm_num

theorem mu_cast (θ : Vec) (s : Prof) : μ2.weight θ s = (qmu θ s : ℝ) := by
  simp only [power, privateForecasts, market, qmu, acc_cast]
  push_cast
  rfl

theorem nu_cast (θ : Vec) (t : Prof) : ν2.weight θ t = (qnu θ t : ℝ) := by
  simp only [power, commonForecast, market, qnu, acc_cast]
  push_cast [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero]
  rfl

/-- The optimal coupling. -/
def optC2 : Coupling μ2 ν2 where
  weight θ s t := (qC θ s t : ℝ)
  nonneg θ s t := by exact_mod_cast qC_nonneg θ s t
  left θ s := by rw [mu_cast]; exact_mod_cast qC_left θ s
  right θ t := by rw [nu_cast]; exact_mod_cast qC_right θ t

/-- The optimal private kernels. -/
def kern2 (i : Fin 2) (r : Vec) : Law Vec where
  weight z := (qg i r z : ℝ)
  nonneg z := by exact_mod_cast qg_nonneg i r z
  sum_one := by
    show ∑ z, (qg i r z : ℝ) = 1
    exact_mod_cast qg_sum i r

theorem simError_opt2 (i : Fin 2) : simError optC2 i (kern2 i) = 39 / 206 := by
  rw [simError_eq]
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (q_err i)
  push_cast [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_mul] at h
  simp only [optC2, kern2, mu_cast]
  exact h

theorem eta2_le : eta μ2 ν2 ≤ 39 / 206 :=
  IndependentProduct.eta_le_feasible _ _ (by norm_num) optC2 kern2
    (fun i ↦ (simError_opt2 i).le)

theorem le_eta2 : 39 / 206 ≤ eta μ2 ν2 := by
  refine le_eta_of_certificate (fun _ ↦ point fun _ ↦ false) optC2 (39 / 206) (fun _ ↦ 1 / 2)
    (fun i θ s z ↦ (qF i θ s z : ℝ)) (fun θ s ↦ (qphi θ s : ℝ)) (fun θ t ↦ (qpsi θ t : ℝ))
    (fun i r ↦ (qkap i r : ℝ)) (fun _ ↦ by norm_num) (by simp) ?_ ?_ ?_ ?_
  · intro i θ s z
    obtain ⟨h0, h1⟩ := qF_bounds i θ s z
    have h0' := (Rat.cast_le (K := ℝ)).mpr h0
    have h1' := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at h0' h1'
    exact ⟨h0', h1'⟩
  · intro θ s t
    exact_mod_cast q_pointwise θ s t
  · intro i r z
    have h := (Rat.cast_le (K := ℝ)).mpr (q_kernel i r z)
    push_cast [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_mul] at h
    simpa only [mu_cast] using h
  · simp only [mu_cast, nu_cast]
    have h := (Rat.cast_le (K := ℝ)).mpr q_value.ge
    push_cast at h
    exact h

theorem eta_leading_two : eta μ2 ν2 = 39 / 206 := le_antisymm eta2_le le_eta2

end

end AppB2

/-- **Appendix B, Table 2 (Example 3.5).** With two independent markets, replacing the private
forecasts by common forecasts (accuracy `3/4`) has replication cost `R₂ = 39/206`. -/
theorem marketCost_leading_two : marketCost privateForecasts commonForecast 2 = 39 / 206 := by
  rw [marketCost, cost, QIS.operational_eq_statistical _ _ (power_prior_eq same_prior 2)]
  exact AppB2.eta_leading_two

end PrivateForecast
