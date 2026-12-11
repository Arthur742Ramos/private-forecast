module

public import PrivateForecast.AppBLeading4Data
public import PrivateForecast.UpperBound

/-!
# Appendix B: Example 3.5 with four markets (`R₄ = 83457711693/310947966464`)

`marketCost privateForecasts commonForecast 4 = 83457711693/310947966464` (Table 2),
`marketCost_leading_four`. The certificate tables and their finite checks (by kernel
evaluation in `ℚ`) are in `PrivateForecast/AppBLeading4Data.lean`; here they are cast to `ℝ`.
Since `ν^{⊗4}(θ, t) = 0` unless `t₀ = t₁`, the coupling and the potential `ψ` are supported on
the diagonal `t = (u, u)`.
-/

@[expose] public section


open scoped BigOperators
open Finset

namespace PrivateForecast
namespace AppB4
open QIS

noncomputable section

/-- `μ^{⊗4}`: four independent markets of Example 3.5, private forecasts. -/
abbrev μ4 := power privateForecasts 4
/-- `ν^{⊗4}`: four independent markets of Example 3.5, common forecasts. -/
abbrev ν4 := power commonForecast 4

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

theorem mu_cast (θ : Vec) (s : Prof) : μ4.weight θ s = (qmu θ s : ℝ) := by
  simp only [power, privateForecasts, market, qmu, acc_cast]
  push_cast
  rfl

theorem nu_cast (θ : Vec) (t : Prof) :
    ν4.weight θ t = if t 0 = t 1 then (qnud θ (t 0) : ℝ) else 0 := by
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
def optC4 : Coupling μ4 ν4 where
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
def kern4 (i : Fin 2) (r : Vec) : Law Vec where
  weight z := (qg i r z : ℝ)
  nonneg z := by exact_mod_cast qg_nonneg i r z
  sum_one := by
    show ∑ z, (qg i r z : ℝ) = 1
    exact_mod_cast qg_sum i r

theorem marginal_optC4 (i : Fin 2) (θ : Vec) (s : Prof) (z : Vec) :
    (∑ t : Prof, if t i = z then optC4.weight θ s t else 0) = (qCd θ s z : ℝ) := by
  rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ z)]
  · simp [optC4]
  · intro t _ ht
    simp only [optC4]
    split_ifs with h1 h2
    · exfalso
      apply ht
      funext j
      fin_cases i <;> fin_cases j <;> simp_all
    · rfl
    · rfl
  · simp

theorem simError_opt4 (i : Fin 2) : simError optC4 i (kern4 i) = 83457711693 / 310947966464 := by
  rw [simError_eq]
  simp only [marginal_optC4]
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (q_err i)
  push_cast at h
  simp only [kern4, mu_cast]
  exact h

theorem eta4_le : eta μ4 ν4 ≤ 83457711693 / 310947966464 :=
  IndependentProduct.eta_le_feasible _ _ (by norm_num) optC4 kern4
    (fun i ↦ (simError_opt4 i).le)

/-- The dual potential `ψ`, extended by `0` off the diagonal. -/
def psi4 (θ : Vec) (t : Prof) : ℝ := if t 0 = t 1 then (qpsid θ (t 0) : ℝ) else 0

theorem sum_psi4 (θ : Vec) :
    ∑ t, psi4 θ t * ν4.weight θ t = ∑ u, (qpsid θ u : ℝ) * qnud θ u := by
  rw [sum_prof]
  simp only [psi4, nu_cast, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem le_eta4 : 83457711693 / 310947966464 ≤ eta μ4 ν4 := by
  refine le_eta_of_certificate (fun _ ↦ point fun _ ↦ false) optC4 (83457711693 / 310947966464)
    (fun _ ↦ 1 / 2) (fun i θ s z ↦ (qF i θ s z : ℝ)) (fun θ s ↦ (qphi θ s : ℝ)) psi4
    (fun i r ↦ (qkap i r : ℝ)) (fun _ ↦ by norm_num) (by simp) ?_ ?_ ?_ ?_
  · intro i θ s z
    obtain ⟨h0, h1⟩ := qF_bounds i θ s z
    have h0' := (Rat.cast_le (K := ℝ)).mpr h0
    have h1' := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at h0' h1'
    exact ⟨h0', h1'⟩
  · intro θ s t
    simp only [Fin.sum_univ_two, psi4]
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
  · simp only [mu_cast, sum_psi4]
    have h := (Rat.cast_le (K := ℝ)).mpr q_value.ge
    push_cast at h
    exact h

theorem eta_leading_four : eta μ4 ν4 = 83457711693 / 310947966464 := le_antisymm eta4_le le_eta4

end

end AppB4

/-- **Appendix B, Table 2 (Example 3.5).** With four independent markets, replacing the
private forecasts by common forecasts (accuracy `3/4`) has replication cost
`R₄ = 83457711693/310947966464`. -/
theorem marketCost_leading_four :
    marketCost privateForecasts commonForecast 4 = 83457711693 / 310947966464 := by
  rw [marketCost, cost, QIS.operational_eq_statistical _ _ (power_prior_eq same_prior 4)]
  exact AppB4.eta_leading_four

end PrivateForecast
