module

public import PrivateForecast.AppBFiveData
public import PrivateForecast.Sec23Product

/-!
# Appendix B: the five-cycle, one market (`R₁ = 9/4720`)

Example 4.6 with `α = 3/4` and `ε = 1/16`: `cost μ ν = η(μ, ν) = 9/4720` (Table 2),
`cost_fiveCycle`. The certificate tables and their finite checks (by kernel evaluation in `ℚ`)
are in `PrivateForecast/AppBFiveData.lean`; here they are cast to `ℝ`.
-/

@[expose] public section


open scoped BigOperators
open Finset

namespace PrivateForecast
namespace AppB5
open QIS Network

/-! ## The structures and the coupling -/

noncomputable section

/-- `μ`: five conditionally independent forecasts of accuracy `3/4`. -/
abbrev μ5 : Information Bool (Fin 5 → Bool) := netSource (3 / 4) (by norm_num) (by norm_num)

/-- `ν`: the network structure on the five-cycle with `ε = 1/16`. -/
abbrev ν5 : Information Bool (Fin 5 → Bool) :=
  netTarget (3 / 4) (by norm_num) (by norm_num) fiveCycle (1 / 16) (by norm_num) (by norm_num)
    fiveCycle_hasEdge

theorem mu_cast (θ : Bool) (s : Fin 5 → Bool) : μ5.weight θ s = (qmu θ s : ℝ) := by
  simp only [netSource, qmu, indep_cast]; push_cast; ring

theorem nu_cast (θ : Bool) (t : Fin 5 → Bool) : ν5.weight θ t = (qnu θ t : ℝ) := by
  simp only [netTarget, qnu, indep_cast, avgShared_cast]; push_cast; ring

/-- The optimal coupling. -/
def optC5 : Coupling μ5 ν5 where
  weight θ s t := (qC θ s t : ℝ)
  nonneg θ s t := by exact_mod_cast qC_nonneg θ s t
  left θ s := by rw [mu_cast]; exact_mod_cast qC_left θ s
  right θ t := by rw [nu_cast]; exact_mod_cast qC_right θ t

/-- The optimal private kernels: keep the forecast with probability `2351/2360`. -/
def kern5 (i : Fin 5) (r : Bool) : Law Bool where
  weight z := (qg i r z : ℝ)
  nonneg z := by exact_mod_cast qg_nonneg i r z
  sum_one := by
    show ∑ z, (qg i r z : ℝ) = 1
    exact_mod_cast qg_sum i r

theorem simError_opt5 (i : Fin 5) : simError optC5 i (kern5 i) = 9 / 4720 := by
  rw [simError_eq]
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (q_err i)
  push_cast [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_mul] at h
  simp only [optC5, kern5, mu_cast]
  exact h

theorem eta5_le : eta μ5 ν5 ≤ 9 / 4720 :=
  IndependentProduct.eta_le_feasible _ _ (by norm_num) optC5 kern5
    (fun i ↦ (simError_opt5 i).le)

theorem le_eta5 : 9 / 4720 ≤ eta μ5 ν5 := by
  refine le_eta_of_certificate (fun _ ↦ point false) optC5 (9 / 4720) (fun _ ↦ 1 / 5)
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

theorem eta_fiveCycle : eta μ5 ν5 = 9 / 4720 := le_antisymm eta5_le le_eta5

end

end AppB5

open Network in
theorem fiveCycle_prior :
    (netSource (3 / 4) (by norm_num) (by norm_num) : QIS.Information Bool (Fin 5 → Bool)).prior =
      (netTarget (3 / 4) (by norm_num) (by norm_num) fiveCycle (1 / 16) (by norm_num)
        (by norm_num) fiveCycle_hasEdge).prior := by
  funext θ
  rw [(netSource_binaryForecast (3 / 4) (by norm_num) (by norm_num)).prior,
    (netTarget_binaryForecast (3 / 4) (by norm_num) (by norm_num) fiveCycle (1 / 16)
      (by norm_num) (by norm_num) fiveCycle_hasEdge).prior]

open Network in
/-- **Appendix B, Table 2 (Example 4.6).** On the five-cycle with `α = 3/4` and `ε = 1/16`,
the one-market replication cost is `R₁ = 9/4720`. -/
theorem cost_fiveCycle :
    cost (netSource (3 / 4) (by norm_num) (by norm_num) : QIS.Information Bool (Fin 5 → Bool))
      (netTarget (3 / 4) (by norm_num) (by norm_num) fiveCycle (1 / 16) (by norm_num)
        (by norm_num) fiveCycle_hasEdge) = 9 / 4720 := by
  rw [cost, QIS.operational_eq_statistical _ _ fiveCycle_prior]
  exact AppB5.eta_fiveCycle

open Network in
/-- The same value as `marketCost _ _ 1` (one market of the product construction). -/
theorem marketCost_fiveCycle_one :
    marketCost (netSource (3 / 4) (by norm_num) (by norm_num) :
        QIS.Information Bool (Fin 5 → Bool))
      (netTarget (3 / 4) (by norm_num) (by norm_num) fiveCycle (1 / 16) (by norm_num)
        (by norm_num) fiveCycle_hasEdge) 1 = 9 / 4720 := by
  rw [marketCost_one _ _ fiveCycle_prior]
  exact cost_fiveCycle

end PrivateForecast
