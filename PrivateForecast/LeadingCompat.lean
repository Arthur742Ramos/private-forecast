module

public import PrivateForecast.LeadingExample
public import PrivateForecast.UpperBound

/-!
# Compatibility in the leading example

Every single firm is compatible (set the common forecast equal to that firm's forecast), but
the pair of both firms is not (Lemma 4.2).
-/

@[expose] public section


open scoped BigOperators

noncomputable section
namespace PrivateForecast
open QIS Finset

/-- The identity kernel on forecasts. -/
def idKernel (r : Bool) : Law Bool where
  weight z := if z = r then 1 else 0
  nonneg z := by split_ifs <;> norm_num
  sum_one := by cases r <;> simp [mass]

/-- The coupling in which the common forecast equals the forecast of firm `i`. -/
def copyCoupling (i : Fin 2) : Coupling privateForecasts commonForecast where
  weight θ s t := if t 0 = s i ∧ t 1 = s i then privateForecasts.weight θ s else 0
  nonneg θ s t := by
    have := privateForecasts.nonneg θ s
    split_ifs <;> first | assumption | exact le_refl 0
  left θ s := by
    obtain ⟨a, b, rfl⟩ := pair_cases s
    fin_cases i <;> cases θ <;> cases a <;> cases b <;>
      simp [sum_pair, privateForecasts, acc]
  right θ t := by
    obtain ⟨a, b, rfl⟩ := pair_cases t
    fin_cases i <;> cases θ <;> cases a <;> cases b <;>
      simp [sum_pair, privateForecasts, commonForecast, acc] <;> norm_num

theorem compatible_leading_singleton (i : Fin 2) :
    Compatible privateForecasts commonForecast {i} := by
  refine ⟨copyCoupling i, fun _ ↦ idKernel, ?_⟩
  intro j hj
  rw [Finset.mem_singleton] at hj
  subst hj
  rw [simError_eq]
  fin_cases j <;> simp [sum_pair, copyCoupling, privateForecasts, idKernel, acc]

/-- Zero simulation error pins down the joint law of the state, the signals and the simulated
signal. -/
theorem row_eq_of_simError_zero (C : Coupling privateForecasts commonForecast) (i : Fin 2)
    (g : Bool → Law Bool) (h : simError C i g = 0) (θ : Bool) (s : Pair) (z : Bool) :
    (∑ t, if t i = z then C.weight θ s t else 0) = g (s i) z * privateForecasts.weight θ s := by
  rw [simError_eq] at h
  have h' : (∑ ω, ∑ s, ∑ z, |(∑ t, if t i = z then C.weight ω s t else 0) -
      g (s i) z * privateForecasts.weight ω s|) = 0 := by linarith
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ ↦ Finset.sum_nonneg fun s _ ↦
    Finset.sum_nonneg fun z _ ↦ abs_nonneg _)).mp h' θ (mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦
    Finset.sum_nonneg fun z _ ↦ abs_nonneg _)).mp h1 s (mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ abs_nonneg _)).mp h2 z (mem_univ _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h3)

theorem not_compatible_leading_pair :
    ¬ Compatible privateForecasts commonForecast univ := by
  rintro ⟨C, g, hg⟩
  have E0 := row_eq_of_simError_zero C 0 (g 0) (hg 0 (mem_univ _))
  have E1 := row_eq_of_simError_zero C 1 (g 1) (hg 1 (mem_univ _))
  have off0 := fun θ s ↦ (coupling_offDiag C θ s).1
  have off1 := fun θ s ↦ (coupling_offDiag C θ s).2
  have a1 := E0 false ![false, true] false
  have a2 := E1 false ![false, true] false
  have b1 := E0 false ![false, false] false
  have b2 := E0 false ![false, true] false
  have b3 := E0 false ![true, false] false
  have b4 := E0 false ![true, true] false
  have b5 := E0 true ![false, false] false
  have b6 := E0 true ![false, true] false
  have b7 := E0 true ![true, false] false
  have b8 := E0 true ![true, true] false
  have c1 := E1 false ![false, false] false
  have c2 := E1 false ![false, true] false
  have c3 := E1 false ![true, false] false
  have c4 := E1 false ![true, true] false
  have c5 := E1 true ![false, false] false
  have c6 := E1 true ![false, true] false
  have c7 := E1 true ![true, false] false
  have c8 := E1 true ![true, true] false
  have r1 := C.right false ![false, false]
  have r2 := C.right true ![false, false]
  simp [sum_pair, privateForecasts, commonForecast, acc, off0, off1]
    at a1 a2 b1 b2 b3 b4 b5 b6 b7 b8 c1 c2 c3 c4 c5 c6 c7 c8 r1 r2
  linarith

end PrivateForecast
