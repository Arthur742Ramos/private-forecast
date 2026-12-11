module

public import PrivateForecast.AppCDual
public import PrivateForecast.AppCDecisionDual

/-!
# The dual form: the inner minimum over couplings is attained

In the dual form of the replication cost (`PrivateForecast/AppCDual.lean`), the examiner's
guaranteed gap `dualObjective P Q w f` is defined as an infimum over couplings. Here it is
shown to be a minimum (`dualObjective_attained`): the gap is a continuous function of the
coupling array, and the couplings form a compact set. Combined with `Dual.dual_form`, `R` is
attained as `max_{w, f} min_γ Σᵢ wᵢ (E_{γᵢ} fᵢ - Vᵢ(fᵢ))` (`dual_form_minmax`).
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Dual
open QIS

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

/-- **Attainment of the inner minimum.** For weights `w` and tests `f` with values in `[0, 1]`,
some coupling attains `dualObjective P Q w f`. -/
theorem dualObjective_attained (hprior : P.prior = Q.prior) (w : Law I)
    (f : (i : I) → (Ω × Profile S × T i → ℝ)) (hf : ∀ i y, f i y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C₀ : Coupling P Q, ∑ i, w i * (testValue P Q C₀ i (f i) - sourceValue P i (f i)) =
      dualObjective P Q w f := by
  classical
  let obj : Decision.DecParams Ω S T → ℝ := fun c ↦
    ∑ i, w i * ((∑ ω, ∑ s, ∑ t, c.1 ω s t * f i (ω, s, t i)) - sourceValue P i (f i))
  have hcont : Continuous obj := by fun_prop
  let C' := independentCoupling P Q hprior (point fun i ↦ Classical.arbitrary (T i))
  let h' : (i : I) → S i → Law (S i × T i) := fun _ _ ↦ point (Classical.arbitrary _)
  obtain ⟨c₀, hc₀, hmin⟩ := (Decision.paramSet_compact (P := P) (Q := Q)).exists_isMinOn
    ⟨_, Decision.mem_paramSet C' h'⟩ hcont.continuousOn
  have key (C : Coupling P Q) : obj (C.weight, fun i x z ↦ h' i x z) =
      ∑ i, w i * (testValue P Q C i (f i) - sourceValue P i (f i)) := rfl
  have key0 : obj c₀ = ∑ i, w i * (testValue P Q (Decision.paramCoupling hc₀) i (f i) -
      sourceValue P i (f i)) := rfl
  refine ⟨Decision.paramCoupling hc₀, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨_, C', rfl⟩ ?_
    rintro _ ⟨C, rfl⟩
    rw [← key0]
    show obj c₀ ≤ ∑ i, w i * (testValue P Q C i (f i) - sourceValue P i (f i))
    rw [← key C]
    exact isMinOn_iff.mp hmin _ (Decision.mem_paramSet C h')
  · exact csInf_le (dual_bddBelow P Q w f hf) ⟨_, rfl⟩

/-- **The dual form as a max–min.** Some weights and tests, together with a coupling attaining
the inner minimum, give exactly `R(μ, ν)`; no weights and tests give more against every
coupling. -/
theorem dual_form_minmax (hprior : P.prior = Q.prior) :
    ∃ (w : Law I) (f : (i : I) → (Ω × Profile S × T i → ℝ)) (C₀ : Coupling P Q),
      (∀ i y, f i y ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, w i * (testValue P Q C₀ i (f i) - sourceValue P i (f i)) = cost P Q ∧
      ∀ C : Coupling P Q, cost P Q ≤ ∑ i, w i * (testValue P Q C i (f i) - sourceValue P i (f i)) := by
  obtain ⟨w, f, hf, he⟩ := exists_dual_eq_cost P Q hprior
  obtain ⟨C₀, hC₀⟩ := dualObjective_attained P Q hprior w f hf
  refine ⟨w, f, C₀, hf, hC₀.trans he, fun C ↦ ?_⟩
  rw [← he]
  exact csInf_le (dual_bddBelow P Q w f hf) ⟨C, rfl⟩

end Dual
end PrivateForecast
end
