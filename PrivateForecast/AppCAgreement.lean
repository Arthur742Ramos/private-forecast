module

public import PrivateForecast.AppCDecision
public import PrivateForecast.LeadingExample

/-!
# A signal about the rival's signals: the decision cost vanishes

The state is a fair bit. Under the source, player `0` sees one forecast `x` and player `1` sees
two forecasts `(y, y')`; the three forecasts are conditionally independent given the state and
each is correct with probability `3/4`. Under the target, player `0` also learns whether
player `1`'s two forecasts agree.

To use one signal type for both players, every signal is a pair of booleans: player `0`'s
source signal `x` is stored as `(x, x)` and its target signal as `(x, c)` with
`c = 1{y = y'}`. This relabelling is injective on the support and changes no cost.

* `keep`: the coupling that leaves all forecasts in place.
* `condIndep_keep`: under `keep`, each player's new signal is conditionally independent of the
  state given its old signal.
* `decCost_agreement`: hence `R^dec = η^dec = 0` (by `Decision.decCost_eq_zero_of_condIndep`).

The companion claims `R > 0` and `R = 3/40` (the value `0.075`) are in
`PrivateForecast/AppCAgreementCost.lean`.
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Agreement
open QIS Decision

/-- A signal: a pair of forecasts. -/
abbrev Sig := Bool × Bool
/-- A profile of signals. -/
abbrev Prof := Profile (fun _ : Fin 2 ↦ Sig)

theorem sum_prof (f : Prof → ℝ) : ∑ s, f s = ∑ a : Sig, ∑ b : Sig, f ![a, b] := by
  rw [← (finTwoArrowEquiv Sig).symm.sum_comp]
  simp [Fintype.sum_prod_type, finTwoArrowEquiv_symm_apply]

theorem prof_eq (a b c d : Sig) : (![a, b] : Prof) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Whether the two forecasts in a signal agree. -/
def agree (p : Sig) : Bool := decide (p.1 = p.2)

/-- The source weight. -/
def wSource (θ : Bool) (s : Prof) : ℝ :=
  1 / 2 * ((if (s 0).2 = (s 0).1 then acc θ (s 0).1 else 0) * (acc θ (s 1).1 * acc θ (s 1).2))

/-- The target weight: player `0` also observes `agree (s 1)`. -/
def wTarget (θ : Bool) (t : Prof) : ℝ :=
  1 / 2 * (acc θ (t 0).1 * ((if (t 0).2 = agree (t 1) then 1 else 0) *
    (acc θ (t 1).1 * acc θ (t 1).2)))

/-- The source: one forecast for player `0`, two for player `1`. -/
def source : Information Bool Prof where
  weight := wSource
  nonneg θ s := by
    have := acc_nonneg θ (s 0).1; have := acc_nonneg θ (s 1).1; have := acc_nonneg θ (s 1).2
    unfold wSource; split_ifs <;> positivity
  total := by
    simp only [sum_prof, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [wSource, acc]; norm_num

/-- The target: player `0` also learns whether player `1`'s forecasts agree. -/
def target : Information Bool Prof where
  weight := wTarget
  nonneg θ t := by
    have := acc_nonneg θ (t 0).1; have := acc_nonneg θ (t 1).1; have := acc_nonneg θ (t 1).2
    unfold wTarget; split_ifs <;> positivity
  total := by
    simp only [sum_prof, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [wTarget, acc, agree]; norm_num

theorem same_prior_agreement : source.prior = target.prior := by
  funext θ
  simp only [Information.prior, mass, sum_prof, Fintype.sum_prod_type, Fintype.sum_bool]
  cases θ <;> simp [source, target, wSource, wTarget, acc, agree] <;> norm_num

/-- What the target reveals, as a function of the source signals. -/
def view (s : Prof) : Prof := ![((s 0).1, agree (s 1)), s 1]

/-- Leave all forecasts in place. -/
def keep : Coupling source target where
  weight θ s t := if t = view s then source.weight θ s else 0
  nonneg θ s t := by split_ifs <;> simp [source.nonneg]
  left θ s := by simp
  right θ t := by
    rw [sum_prof]
    obtain ⟨a, b, rfl⟩ : ∃ a b, t = ![a, b] := ⟨t 0, t 1, by funext i; fin_cases i <;> rfl⟩
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, view, Matrix.cons_val_zero,
      Matrix.cons_val_one, prof_eq]
    cases θ <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp [source, target, wSource, wTarget, acc, agree] <;> norm_num

theorem pairLaw_keep (i : Fin 2) (θ : Bool) (z : Sig × Sig) :
    pairLaw (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) keep i θ z =
      ∑ s : Prof, if s i = z.1 ∧ view s i = z.2 then wSource θ s else 0 := by
  unfold pairLaw
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_eq_single (view s)]
  · by_cases h : s i = z.1 ∧ view s i = z.2
    · simp [h, keep, source]
    · rw [if_neg h, if_neg h]
  · intro t _ ht
    simp [keep, ht]
  · simp

theorem oldLaw_source (i : Fin 2) (θ : Bool) (x : Sig) :
    oldLaw (S := fun _ : Fin 2 ↦ Sig) source i θ x = ∑ s : Prof, if s i = x then wSource θ s else 0 :=
  rfl

/-- Under `keep`, each player's new signal is conditionally independent of the state given its
old signal. -/
theorem condIndep_keep (i : Fin 2) (θ : Bool) (x y : Sig) :
    pairLaw (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) keep i θ (x, y) *
        (∑ θ', oldLaw (S := fun _ : Fin 2 ↦ Sig) source i θ' x) =
      oldLaw (S := fun _ : Fin 2 ↦ Sig) source i θ x *
        ∑ θ', pairLaw (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) keep i θ' (x, y) := by
  simp only [pairLaw_keep, oldLaw_source, sum_prof, Fintype.sum_prod_type, Fintype.sum_bool]
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  fin_cases i <;> cases θ <;> cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;>
    simp [view, wSource, acc, agree] <;> norm_num

/-- **`R^dec = η^dec = 0`** for the agreement example. -/
theorem decCost_agreement :
    decCost (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) source target = 0 ∧
      etaDec (S := fun _ : Fin 2 ↦ Sig) (T := fun _ : Fin 2 ↦ Sig) source target = 0 :=
  decCost_eq_zero_of_condIndep source target same_prior_agreement keep condIndep_keep

end Agreement
end PrivateForecast
end
