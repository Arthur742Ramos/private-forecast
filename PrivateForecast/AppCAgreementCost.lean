module

public import PrivateForecast.AppCAgreementData
public import PrivateForecast.UpperBound

/-!
# The agreement example: `R = 3/40 > 0 = R^dec`

For the structures `Agreement.source` and `Agreement.target` of
`PrivateForecast/AppCAgreement.lean` (player `0` additionally learns whether player `1`'s two
forecasts agree), the replication cost over all games is exactly `3/40`
(`cost_agreement`), while the decision cost is `0` (`Agreement.decCost_agreement`). Hence
the gap between decision environments and all games is strict (`decCost_lt_cost_agreement`).

The certificate tables and their finite checks (by kernel evaluation in `ℚ`) are in
`PrivateForecast/AppCAgreementData.lean`; here they are cast to `ℝ`:

* upper bound: the coupling `optCA` and the kernels `kernA` have simulation error `3/40` for
  both players;
* lower bound: the dual certificate of `le_eta_of_certificate` with weights `1/5` and `4/5`.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace PrivateForecast
namespace Agreement
open QIS

noncomputable section

theorem acc_cast (θ b : Bool) : acc θ b = ((qacc θ b : ℚ) : ℝ) := by
  unfold acc qacc; split_ifs <;> norm_num

theorem mu_cast (θ : Bool) (s : Prof) : source.weight θ s = (qmu θ s : ℝ) := by
  simp only [source, wSource, qmu, acc_cast]
  push_cast [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero]
  rfl

theorem nu_cast (θ : Bool) (t : Prof) : target.weight θ t = (qnu θ t : ℝ) := by
  simp only [target, wTarget, qnu, acc_cast]
  push_cast [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_one]
  rfl

/-- The optimal coupling. -/
def optCA : Coupling source target where
  weight θ s t := (qC θ s t : ℝ)
  nonneg θ s t := by exact_mod_cast qC_nonneg θ s t
  left θ s := by rw [mu_cast]; exact_mod_cast qC_left θ s
  right θ t := by rw [nu_cast]; exact_mod_cast qC_right θ t

/-- The optimal private kernels. -/
def kernA (i : Fin 2) (r : Sig) : Law Sig where
  weight z := (qg i r z : ℝ)
  nonneg z := by exact_mod_cast qg_nonneg i r z
  sum_one := by
    show ∑ z, (qg i r z : ℝ) = 1
    exact_mod_cast qg_sum i r

theorem simError_optA (i : Fin 2) :
    simError (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) optCA i (kernA i) =
      3 / 40 := by
  rw [simError_eq]
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (q_err i)
  push_cast [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_mul] at h
  simp only [optCA, kernA, mu_cast]
  exact h

theorem etaA_le : eta (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) source target ≤
    3 / 40 :=
  IndependentProduct.eta_le_feasible _ _ (by norm_num) optCA kernA
    (fun i ↦ (simError_optA i).le)

theorem le_etaA : 3 / 40 ≤ eta (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig)
    source target := by
  refine le_eta_of_certificate (fun _ ↦ point (false, false)) optCA (3 / 40)
    (fun i ↦ (qw i : ℝ))
    (fun i θ s z ↦ (qF i θ s z : ℝ)) (fun θ s ↦ (qphi θ s : ℝ)) (fun θ t ↦ (qpsi θ t : ℝ))
    (fun i r ↦ (qkap i r : ℝ)) (fun i ↦ by exact_mod_cast qw_nonneg i) ?_ ?_ ?_ ?_ ?_
  · exact_mod_cast qw_sum
  · intro i θ s z
    obtain ⟨h0, h1⟩ := qF_bounds i θ s z
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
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

/-- `η(μ, ν) = 3/40` for the agreement example. -/
theorem eta_agreement :
    eta (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) source target = 3 / 40 :=
  le_antisymm etaA_le le_etaA

/-- **The agreement example: `R(μ, ν) = 3/40`** (the value `0.075`), exactly. -/
theorem cost_agreement :
    cost (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) source target = 3 / 40 := by
  rw [cost, QIS.operational_eq_statistical _ _ same_prior_agreement]
  exact eta_agreement

/-- `R(μ, ν) > 0` for the agreement example. -/
theorem cost_agreement_pos :
    0 < cost (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) source target := by
  rw [cost_agreement]; norm_num

/-- **Strict gap.** Decision environments do not detect the change of information in the
agreement example, while the full class of games does: `R^dec = 0 < 3/40 = R`. -/
theorem decCost_lt_cost_agreement :
    Decision.decCost (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) source target = 0 ∧
      cost (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) source target = 3 / 40 ∧
      Decision.decCost (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) source target <
        cost (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) source target := by
  refine ⟨decCost_agreement.1, cost_agreement, ?_⟩
  rw [decCost_agreement.1, cost_agreement]; norm_num

end

end Agreement
end PrivateForecast
