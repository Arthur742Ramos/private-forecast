module

public import PrivateForecast.AppCApproxExamples
public import PrivateForecast.LeadingExample

/-!
# Approximate reproduction: the alternative game for the constant example

The structures of `ConstantExample` (a uniform binary state; the source is uninformative; in
the target, player `0` observes a forecast of accuracy `3/4` and player `1` observes nothing),
written as profile structures so that the supremum `R_ε = approxCost` applies: every source
signal is `Unit`; player `0`'s target signal is the forecast and player `1`'s target signal is
the constant `false`.

In the *alternative game*, player `0` guesses the state and is paid `1` for a correct guess,
and player `1` is indifferent; the source always recommends `(0, 0)`. Under the target,
reporting the forecast earns `3/4` whatever the rule, while following earns at most
`1/2 + ε` under any rule whose outcome is within `ε` of the source outcome. Hence
`r_ε ≥ 1/4 - ε` in this game (`alternative_approxMinimum_ge`) and `R_ε ≥ 1/4 - ε`
(`alternative_approxCost_ge`). For `0 < ε ≤ 1/8` this is strictly above the least regret
`1/4 - 2ε` of the game of `ConstantExample` (`alternative_gt_constant`).
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Approx
namespace AlternativeGame
open QIS

/-- No source signal. -/
abbrev Src : Fin 2 → Type := fun _ ↦ Unit
/-- Target signals: player `0`'s forecast; player `1`'s signal is always `false`. -/
abbrev Tgt : Fin 2 → Type := fun _ ↦ Bool
/-- Actions: a bit. -/
abbrev Act : Fin 2 → Type := fun _ ↦ Bool

/-- Uniform state and no signal. -/
def source : Information Bool (Profile Src) where
  weight _ _ := (1 / 2 : ℝ)
  nonneg _ _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

/-- Player `0` sees a forecast of accuracy `3/4`; player `1` sees nothing. -/
def target : Information Bool (Profile Tgt) where
  weight θ t := (if t 1 = false then 1 else 0) * (if t 0 = θ then (3 / 8 : ℝ) else 1 / 8)
  nonneg θ t := by split_ifs <;> norm_num
  total := by
    simp only [Fintype.sum_bool]
    rw [sum_pair, sum_pair]
    simp; norm_num

theorem same_prior : source.prior = target.prior := by
  funext θ
  simp only [Information.prior, mass, source, target]
  rw [sum_pair]
  cases θ <;> simp <;> norm_num

/-- Player `0` is paid for guessing the state; player `1` is indifferent. -/
def game : Game (Fin 2) Bool Act where
  utility i θ a := if i = 0 then (if a 0 = θ then 1 else 0) else 0
  bounded i _ a := by split_ifs <;> simp

/-- The source always recommends `(0, 0)`. -/
def sourceRule : Bool → Profile Src → Law (Profile Act) := fun _ _ ↦ point fun _ ↦ false

/-- The source outcome. -/
abbrev ν : Bool → Profile Act → ℝ := Regret.outcome source sourceRule

theorem source_obedient : game.Obedient (fun i s ↦ s i) source sourceRule := by
  intro i r e
  simp only [sourceRule, expected_point', Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases i
  · simp only [game, source]
    cases e false <;> simp
  · simp [game]

/-- The rule that always recommends `(0, 0)` reproduces the source outcome. -/
def constRule : Bool → Profile Tgt → Law (Profile Act) := fun _ _ ↦ point fun _ ↦ false

theorem outcome_const : Regret.outcome target constRule = ν := by
  funext θ a
  simp only [Regret.outcome, constRule, sourceRule, ← sum_mul]
  congr 1
  simp only [target, source]
  rw [sum_pair]
  cases θ <;> simp <;> norm_num

/-- Following earns at most `1/2 + ε` when the outcome is within `ε` of the source outcome. -/
theorem follow_le (τ : Bool → Profile Tgt → Law (Profile Act)) {ε : ℝ}
    (hτ : outcomeTV (Regret.outcome target τ) ν ≤ ε) :
    game.follow target τ 0 ≤ 1 / 2 + ε := by
  unfold Game.follow
  rw [payoff_eq_outcome target τ (fun θ a ↦ game.utility 0 θ a)]
  have hsrc : ∑ x : Bool × Profile Act, ν x.1 x.2 * game.utility 0 x.1 x.2 = 1 / 2 := by
    rw [← payoff_eq_outcome source sourceRule (fun θ a ↦ game.utility 0 θ a)]
    simp [payoff, sourceRule, expected_point', game, source]
  have hmass : mass (fun x : Bool × Profile Act ↦ Regret.outcome target τ x.1 x.2) =
      mass (fun x : Bool × Profile Act ↦ ν x.1 x.2) := by
    unfold mass
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun x ↦ ν x.1 x.2),
      outcome_total, outcome_total]
  have := test_bound _ _ (fun x : Bool × Profile Act ↦ game.utility 0 x.1 x.2) hmass
    (fun x ↦ (game.bounded 0 x.1 x.2).1) (fun x ↦ (game.bounded 0 x.1 x.2).2)
  unfold outcomeTV at hτ
  linarith

/-- Reporting the forecast earns `3/4` under every target rule. -/
theorem deviate_eq (τ : Bool → Profile Tgt → Law (Profile Act)) :
    game.deviate (fun i t ↦ t i) target τ 0 (fun t _ ↦ t) = 3 / 4 := by
  unfold Game.deviate payoff
  have h (θ : Bool) (t : Profile Tgt) :
      Rows.expected (τ θ t) (fun a ↦ game.utility 0 θ (Function.update a 0 (t 0))) =
        if t 0 = θ then 1 else 0 := by
    have hone := (τ θ t).sum_one
    unfold mass at hone
    simp only [Rows.expected, game, Function.update_self, ite_true]
    split_ifs <;> simp [hone]
  simp only [h, target]
  simp only [Fintype.sum_bool]
  rw [sum_pair, sum_pair]
  simp; norm_num

/-- **The alternative game.** Every target rule whose outcome is within `ε` of the source
outcome has regret at least `1/4 - ε`. -/
theorem alternative_approxMinimum_ge (ε : ℝ) (h0 : 0 ≤ ε) :
    1 / 4 - ε ≤ approxMinimum game (fun i t ↦ t i) target ν ε := by
  have hne : ∃ τ, outcomeTV (Regret.outcome target τ) ν ≤ ε :=
    ⟨constRule, by rw [outcome_const, outcomeTV_self]; exact h0⟩
  refine le_approxMinimum game _ target ν hne _ fun τ hτ ↦ ?_
  have hg := Regret.gain_le_maximum game (fun i t ↦ t i) target τ 0 (fun t _ ↦ t)
  rw [deviate_eq] at hg
  linarith [follow_le τ hτ]

/-- **`R_ε ≥ 1/4 - ε`** for the structures of the constant example. -/
theorem alternative_approxCost_ge (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    1 / 4 - ε ≤ approxCost source target ε :=
  (alternative_approxMinimum_ge ε h0).trans
    (le_approxCost source target same_prior h0 h1 game sourceRule source_obedient)

/-- For `0 < ε ≤ 1/8` the alternative game's least regret, and hence `R_ε`, are strictly above
the least regret `1/4 - 2ε` of the game of `ConstantExample` (the same structures, with
player `1`'s empty target signal written there as a separate observation map). -/
theorem alternative_gt_constant (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 8) :
    approxMinimum ConstantExample.game ConstantExample.obs ConstantExample.target
        ConstantExample.ν ε < approxMinimum game (fun i t ↦ t i) target ν ε ∧
      approxMinimum ConstantExample.game ConstantExample.obs ConstantExample.target
        ConstantExample.ν ε < approxCost source target ε := by
  have hc := (ConstantExample.constant_example.2.2 ε h0.le h1)
  have ha := alternative_approxMinimum_ge ε h0.le
  have hR := alternative_approxCost_ge ε h0.le (by linarith)
  rw [hc]
  exact ⟨by linarith, by linarith⟩

end AlternativeGame
end Approx
end PrivateForecast
end
