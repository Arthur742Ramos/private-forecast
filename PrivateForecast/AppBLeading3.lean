module

public import PrivateForecast.AppBLeading3Data
public import PrivateForecast.UpperBound

/-!
# Appendix B: Example 3.5 with three markets (`R₃ = 501541/2126080`)

`marketCost privateForecasts commonForecast 3 = 501541/2126080` (Table 2),
`marketCost_leading_three`. The certificate tables and their finite checks (by kernel
evaluation in `ℚ`) are in `PrivateForecast/AppBLeading3Data.lean`; here they are cast to `ℝ`.
Since `ν^{⊗3}(θ, t) = 0` unless `t₀ = t₁`, the coupling and the potential `ψ` are supported on
the diagonal `t = (u, u)`.
-/

@[expose] public section


open scoped BigOperators
open Finset

namespace PrivateForecast
namespace AppB3
open QIS

noncomputable section

/-- `μ^{⊗3}`: three independent markets of Example 3.5, private forecasts. -/
abbrev μ3 := power privateForecasts 3
/-- `ν^{⊗3}`: three independent markets of Example 3.5, common forecasts. -/
abbrev ν3 := power commonForecast 3

theorem acc_cast (θ b : Bool) : acc θ b = ((qacc θ b : ℚ) : ℝ) := by
  unfold acc qacc; split_ifs <;> norm_num

theorem sum_prof (f : Prof → ℝ) : ∑ t, f t = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv Vec).symm.sum_comp]
  simp [Fintype.sum_prod_type, finTwoArrowEquiv_symm_apply]

theorem sum_diag {α : Type} [Fintype α] [DecidableEq α] (f : α → ℝ) :
    (∑ a : α, ∑ b : α, if a = b then f a else 0) = ∑ a, f a := by
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem mu_cast (θ : Vec) (s : Prof) : μ3.weight θ s = (qmu θ s : ℝ) := by
  simp only [power, privateForecasts, market, qmu, acc_cast]
  push_cast
  rfl

theorem nu_cast (θ : Vec) (t : Prof) :
    ν3.weight θ t = if t 0 = t 1 then (qnud θ (t 0) : ℝ) else 0 := by
  simp only [power, commonForecast, market]
  split_ifs with h
  · simp only [h, ite_true, qnud, acc_cast]
    push_cast
    rfl
  · obtain ⟨k, hk⟩ : ∃ k, t 0 k ≠ t 1 k := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact prod_eq_zero (mem_univ k) (by simp [hk])

/-- The optimal coupling (supported on `t₀ = t₁`). -/
def optC3 : Coupling μ3 ν3 where
  weight θ s t := if t 0 = t 1 then (qCd θ s (t 0) : ℝ) else 0
  nonneg θ s t := by
    split_ifs
    · exact_mod_cast qCd_nonneg θ s (t 0)
    · exact le_rfl
  left θ s := by
    rw [sum_prof, mu_cast]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    trans ∑ u, (qCd θ s u : ℝ)
    · exact sum_diag (fun u : Vec ↦ (qCd θ s u : ℝ))
    · exact_mod_cast qCd_left θ s
  right θ t := by
    rw [nu_cast]
    split_ifs with h
    · exact_mod_cast qCd_right θ (t 0)
    · simp

/-- The optimal private kernels. -/
def kern3 (i : Fin 2) (r : Vec) : Law Vec where
  weight z := (qg i r z : ℝ)
  nonneg z := by exact_mod_cast qg_nonneg i r z
  sum_one := by
    show ∑ z, (qg i r z : ℝ) = 1
    exact_mod_cast qg_sum i r

theorem marginal_optC3 (i : Fin 2) (θ : Vec) (s : Prof) (z : Vec) :
    (∑ t : Prof, if t i = z then optC3.weight θ s t else 0) = (qCd θ s z : ℝ) := by
  rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ z)]
  · simp [optC3]
  · intro t _ ht
    simp only [optC3]
    split_ifs with h1 h2
    · exfalso
      apply ht
      funext j
      fin_cases i <;> fin_cases j <;> simp_all
    · rfl
    · rfl
  · simp

theorem simError_opt3 (i : Fin 2) : simError optC3 i (kern3 i) = 501541 / 2126080 := by
  rw [simError_eq]
  simp only [marginal_optC3]
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (q_err i)
  push_cast at h
  simp only [kern3, mu_cast]
  exact h

theorem eta3_le : eta μ3 ν3 ≤ 501541 / 2126080 :=
  IndependentProduct.eta_le_feasible _ _ (by norm_num) optC3 kern3
    (fun i ↦ (simError_opt3 i).le)

/-- The dual potential `ψ`, extended by `0` off the diagonal. -/
def psi3 (θ : Vec) (t : Prof) : ℝ := if t 0 = t 1 then (qpsid θ (t 0) : ℝ) else 0

theorem sum_psi3 (θ : Vec) :
    ∑ t, psi3 θ t * ν3.weight θ t = ∑ u, (qpsid θ u : ℝ) * qnud θ u := by
  rw [sum_prof]
  simp only [psi3, nu_cast, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem le_eta3 : 501541 / 2126080 ≤ eta μ3 ν3 := by
  refine le_eta_of_certificate (fun _ ↦ point fun _ ↦ false) optC3 (501541 / 2126080)
    (fun _ ↦ 1 / 2) (fun i θ s z ↦ (qF i θ s z : ℝ)) (fun θ s ↦ (qphi θ s : ℝ)) psi3
    (fun i r ↦ (qkap i r : ℝ)) (fun _ ↦ by norm_num) (by simp) ?_ ?_ ?_ ?_
  · intro i θ s z
    obtain ⟨h0, h1⟩ := qF_bounds i θ s z
    have h0' := (Rat.cast_le (K := ℝ)).mpr h0
    have h1' := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at h0' h1'
    exact ⟨h0', h1'⟩
  · intro θ s t
    simp only [Fin.sum_univ_two, psi3]
    split_ifs with h
    · have := q_pointwise θ s (t 0)
      rw [← h]
      exact_mod_cast this
    · have h1 : (qphi θ s : ℝ) ≤ 0 := by exact_mod_cast qphi_nonpos θ s
      have h2 : (0 : ℝ) ≤ qF 0 θ s (t 0) := by exact_mod_cast (qF_bounds 0 θ s (t 0)).1
      have h3 : (0 : ℝ) ≤ qF 1 θ s (t 1) := by exact_mod_cast (qF_bounds 1 θ s (t 1)).1
      linarith
  · intro i r z
    have h := (Rat.cast_le (K := ℝ)).mpr (q_kernel i r z)
    push_cast [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_mul] at h
    simpa only [mu_cast] using h
  · simp only [mu_cast, sum_psi3]
    have h := (Rat.cast_le (K := ℝ)).mpr q_value.ge
    push_cast at h
    exact h

theorem eta_leading_three : eta μ3 ν3 = 501541 / 2126080 := le_antisymm eta3_le le_eta3

end

end AppB3

/-- **Appendix B, Table 2 (Example 3.5).** With three independent markets, replacing the
private forecasts by common forecasts (accuracy `3/4`) has replication cost
`R₃ = 501541/2126080`. -/
theorem marketCost_leading_three :
    marketCost privateForecasts commonForecast 3 = 501541 / 2126080 := by
  rw [marketCost, cost, QIS.operational_eq_statistical _ _ (power_prior_eq same_prior 3)]
  exact AppB3.eta_leading_three

end PrivateForecast
