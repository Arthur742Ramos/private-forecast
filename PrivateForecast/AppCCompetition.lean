module

public import PrivateForecast.AppCApproxExamples
public import PrivateForecast.LeadingExample

/-!
# A game with strategic interaction: competing for a market

Two firms choose which demand state to serve. Serving the wrong state pays `0`; serving the
realized state pays `1` alone and `1 - κ` when the rival serves the same state. The structures
are those of the leading example: private forecasts `μ` and a common forecast `ν`.

* `obedient_private`, `strict_private`: following one's own private forecast is obedient, and
  strictly so, under `μ`.
* `obedient_common`, `strict_common`: following the common forecast is obedient under `ν`
  when `κ ≤ 2/3`, and strictly so when `κ < 2/3`.
* `fixedMinimum_private_to_common`: from private to common forecasts the least regret is `0`.
* `fixedMinimum_common_to_private`: from common to private forecasts the least regret is
  exactly `3κ/32`; at `κ = 2/3` it equals `R(ν, μ) = 1/16` (`competition_attains_reverse`).
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Competition
open QIS Approx

variable (κ : ℝ)

/-- The competition game `G_κ`. -/
def game (h0 : 0 ≤ κ) (h1 : κ ≤ 1) : Game (Fin 2) Bool (fun _ ↦ Bool) where
  utility i θ a := if a i = θ then (if a 0 = a 1 then 1 - κ else 1) else 0
  bounded i θ a := by
    refine ⟨?_, ?_⟩ <;> split_ifs <;> linarith

variable {κ}

/-- Under `μ`, each firm serves the state its private forecast indicates. -/
def followPrivate : Bool → Pair → Law Pair := fun _ s ↦ point s

/-- Under `ν`, both firms serve the state the common forecast indicates. -/
def followCommon : Bool → Pair → Law Pair := fun _ t ↦ point t

theorem acc_pos (θ b : Bool) : 0 < acc θ b := by unfold acc; split_ifs <;> norm_num

theorem private_pos (θ : Bool) (s : Pair) : 0 < privateForecasts.weight θ s := by
  have := acc_pos θ (s 0); have := acc_pos θ (s 1)
  simp only [privateForecasts]; positivity

/-! ### (a) Equilibrium -/

/-- Strict obedience under private forecasts: in every cell, any change of action loses. -/
theorem strict_private (h0 : 0 < κ) (h1 : κ ≤ 1) (i : Fin 2) (r : Bool) (e : Bool → Bool)
    (he : e r ≠ r) :
    ∑ x : Bool × Pair, (if x.2 i = r then privateForecasts.weight x.1 x.2 else 0) *
        Rows.expected (followPrivate x.1 x.2)
          (fun a ↦ (game κ h0.le h1).utility i x.1 (Function.update a i (e (a i)))) <
      ∑ x : Bool × Pair, (if x.2 i = r then privateForecasts.weight x.1 x.2 else 0) *
        Rows.expected (followPrivate x.1 x.2) ((game κ h0.le h1).utility i x.1) := by
  have her : e r = !r := by cases r <;> cases h : e _ <;> simp_all
  simp only [followPrivate, expected_point', Fintype.sum_prod_type, Fintype.sum_bool, sum_pair]
  fin_cases i <;> cases r <;>
    simp [her, game, privateForecasts, acc, Function.update_apply] <;> nlinarith

theorem obedient_private (h0 : 0 < κ) (h1 : κ ≤ 1) :
    (game κ h0.le h1).Obedient (fun i s ↦ s i) privateForecasts followPrivate := by
  classical
  intro i r e
  by_cases he : e r = r
  · refine le_of_eq (sum_congr rfl fun x _ ↦ ?_)
    by_cases hx : x.2 i = r
    · simp only [hx, if_true, followPrivate, expected_point']
      rw [he, ← hx, Function.update_eq_self]
    · simp [hx]
  · have := strict_private h0 h1 i r e he
    convert this.le

/-- Obedience under the common forecast for `κ ≤ 2/3`, strict for `κ < 2/3`. -/
theorem strict_common (h0 : 0 ≤ κ) (h1 : κ < 2 / 3) (i : Fin 2) (r : Bool) (e : Bool → Bool)
    (he : e r ≠ r) :
    ∑ x : Bool × Pair, (if x.2 i = r then commonForecast.weight x.1 x.2 else 0) *
        Rows.expected (followCommon x.1 x.2)
          (fun a ↦ (game κ h0 (by linarith)).utility i x.1 (Function.update a i (e (a i)))) <
      ∑ x : Bool × Pair, (if x.2 i = r then commonForecast.weight x.1 x.2 else 0) *
        Rows.expected (followCommon x.1 x.2) ((game κ h0 (by linarith)).utility i x.1) := by
  have her : e r = !r := by cases r <;> cases h : e _ <;> simp_all
  simp only [followCommon, expected_point', Fintype.sum_prod_type, Fintype.sum_bool, sum_pair]
  fin_cases i <;> cases r <;>
    simp [her, game, commonForecast, acc, Function.update_apply] <;> nlinarith

theorem obedient_common (h0 : 0 ≤ κ) (h1 : κ ≤ 2 / 3) :
    (game κ h0 (by linarith)).Obedient (fun i s ↦ s i) commonForecast followCommon := by
  classical
  intro i r e
  by_cases he : e r = r
  · refine le_of_eq (sum_congr rfl fun x _ ↦ ?_)
    by_cases hx : x.2 i = r
    · simp only [hx, if_true, followCommon, expected_point']
      rw [he, ← hx, Function.update_eq_self]
    · simp [hx]
  · have her : e r = !r := by cases r <;> cases h : e _ <;> simp_all
    simp only [followCommon, expected_point', Fintype.sum_prod_type, Fintype.sum_bool, sum_pair]
    fin_cases i <;> cases r <;>
      simp [her, game, commonForecast, acc, Function.update_apply] <;> nlinarith

/-! ### (b) From private to common forecasts the cost in `G_κ` is zero -/

/-- The chance that the common forecast equals `c` given the private forecasts `r`: `1` if
both agree with `c`, `1/2` if they disagree, `0` otherwise. -/
def pick (r : Pair) (c : Bool) : ℝ :=
  if r 0 = r 1 then (if r 0 = c then 1 else 0) else 1 / 2

/-- Recommend the private forecasts `r` with their conditional law given the common forecast. -/
def splitRule : Bool → Pair → Law Pair := fun θ t ↦
  if t 0 = t 1 then
    (⟨fun r ↦ privateForecasts.weight θ r * pick r (t 0) / (1 / 2 * acc θ (t 0)),
      fun r ↦ by
        have := privateForecasts.nonneg θ r
        have := acc_pos θ (t 0)
        have : 0 ≤ pick r (t 0) := by unfold pick; split_ifs <;> norm_num
        positivity,
      by
        have := acc_pos θ (t 0)
        unfold mass
        rw [← sum_div, div_eq_one_iff_eq (by positivity), sum_pair]
        cases θ <;> cases t 0 <;> simp [privateForecasts, pick, acc] <;> norm_num⟩ : Law Pair)
  else point t

theorem outcome_splitRule :
    Regret.outcome commonForecast splitRule = Regret.outcome privateForecasts followPrivate := by
  funext θ a
  simp only [Regret.outcome, followPrivate, sum_pair]
  obtain ⟨x, y, rfl⟩ := pair_cases a
  cases θ <;> cases x <;> cases y <;>
    simp [splitRule, commonForecast, privateForecasts, pick, acc, point] <;> norm_num

theorem maximum_splitRule (h0 : 0 < κ) (h1 : κ ≤ 1) :
    Regret.maximum (game κ h0.le h1) (fun i t ↦ t i) commonForecast splitRule ≤ 0 := by
  rw [Regret.maximum_le_iff]
  intro i d
  simp only [Game.deviate, Game.follow, payoff, Rows.expected, Fintype.sum_bool, sum_pair]
  fin_cases i <;>
    simp [splitRule, commonForecast, privateForecasts, pick, acc, game, Function.update_apply] <;>
    cases d false false <;> cases d false true <;> cases d true false <;> cases d true true <;>
    norm_num <;> nlinarith

/-- **(b)** From private to common forecasts the least regret in `G_κ` is `0`. -/
theorem fixedMinimum_private_to_common (h0 : 0 < κ) (h1 : κ ≤ 1) :
    Regret.fixedMinimum (game κ h0.le h1) (fun i t ↦ t i) commonForecast
      (Regret.outcome privateForecasts followPrivate) = 0 := by
  have hb : BddBelow {v | ∃ τ, Regret.outcome commonForecast τ =
      Regret.outcome privateForecasts followPrivate ∧
      Regret.maximum (game κ h0.le h1) (fun i t ↦ t i) commonForecast τ = v} :=
    ⟨0, by rintro _ ⟨τ, _, rfl⟩; exact Regret.maximum_nonneg _ _ _ τ⟩
  refine le_antisymm ((csInf_le hb ⟨splitRule, outcome_splitRule, rfl⟩).trans
    (maximum_splitRule h0 h1)) (le_csInf ⟨_, splitRule, outcome_splitRule, rfl⟩ ?_)
  rintro _ ⟨τ, _, rfl⟩
  exact Regret.maximum_nonneg _ _ _ τ

/-! ### (c) From common to private forecasts the least regret is `3κ/32` -/

/-- The prescribed outcome: both firms serve the common forecast. -/
abbrev commonOutcome : Bool → Pair → ℝ := Regret.outcome commonForecast followCommon

theorem payoff_congr_support {Ω X A : Type} [Fintype Ω] [Fintype X] [Fintype A]
    (P : Information Ω X) (τ : Ω → X → Law A) {f g : Ω → X → A → ℝ}
    (h : ∀ θ x a, τ θ x a ≠ 0 → f θ x a = g θ x a) : payoff P τ f = payoff P τ g := by
  unfold payoff Rows.expected
  refine sum_congr rfl fun θ _ ↦ sum_congr rfl fun x _ ↦ congrArg _ (sum_congr rfl fun a _ ↦ ?_)
  by_cases ha : τ θ x a = 0
  · simp [ha]
  · rw [h θ x a ha]

theorem payoff_sub' {Ω X A : Type} [Fintype Ω] [Fintype X] [Fintype A]
    (P : Information Ω X) (τ : Ω → X → Law A) (f g : Ω → X → A → ℝ) :
    payoff P τ (fun θ x a ↦ f θ x a - g θ x a) = payoff P τ f - payoff P τ g := by
  simp only [payoff, Rows.expected, mul_sub, sum_sub_distrib]

/-- A function of the state and signals only. -/
theorem payoff_signal {Ω X A : Type} [Fintype Ω] [Fintype X] [Fintype A]
    (P : Information Ω X) (τ : Ω → X → Law A) (f : Ω → X → ℝ) :
    payoff P τ (fun θ x _ ↦ f θ x) = ∑ θ, ∑ x, P.weight θ x * f θ x := by
  unfold payoff Rows.expected
  refine sum_congr rfl fun θ _ ↦ sum_congr rfl fun x _ ↦ ?_
  have h := (τ θ x).sum_one
  unfold mass at h
  rw [← sum_mul, h, one_mul]

theorem ind_nonneg (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by
  split <;> norm_num

/-- Every reproduction recommends the same action to both firms. -/
theorem support_diag (τ : Bool → Pair → Law Pair)
    (hτ : Regret.outcome privateForecasts τ = commonOutcome) (θ : Bool) (t a : Pair)
    (ha : τ θ t a ≠ 0) : a 0 = a 1 := by
  by_contra hne
  have h := congrFun (congrFun hτ θ) a
  have h0 : commonOutcome θ a = 0 := by
    simp only [commonOutcome, Regret.outcome, followCommon, point]
    refine sum_eq_zero fun t' _ ↦ ?_
    by_cases ht : t' = a
    · subst ht; simp [commonForecast, hne]
    · simp [ht]
  rw [h0, Regret.outcome] at h
  have := (sum_eq_zero_iff_of_nonneg fun t _ ↦ mul_nonneg (privateForecasts.nonneg θ t)
    ((τ θ t).nonneg a)).mp h t (mem_univ t)
  exact ha ((mul_eq_zero.mp this).resolve_left (private_pos θ t).ne')

/-- Any reproduction leaves some firm a gain of at least `3κ/32`. -/
theorem maximum_ge (h0 : 0 < κ) (h1 : κ ≤ 1) (τ : Bool → Pair → Law Pair)
    (hτ : Regret.outcome privateForecasts τ = commonOutcome) :
    3 / 32 * κ ≤ Regret.maximum (game κ h0.le h1) (fun i t ↦ t i) privateForecasts τ := by
  set G := game κ h0.le h1
  let x (i : Fin 2) : ℝ := payoff privateForecasts τ
    (fun θ t a ↦ if t i = θ ∧ a 0 = θ then 1 else 0)
  -- the recommended action is correct with probability `3/4`
  have hB : payoff privateForecasts τ (fun θ _ a ↦ if a 0 = θ then 1 else 0) = 3 / 4 := by
    rw [payoff_eq_outcome privateForecasts τ (fun θ a ↦ if a 0 = θ then 1 else 0), hτ,
      commonOutcome, ← payoff_eq_outcome commonForecast followCommon
        (fun θ a ↦ if a 0 = θ then 1 else 0)]
    simp only [payoff, followCommon, expected_point', Fintype.sum_bool, sum_pair]
    simp [commonForecast, acc]; norm_num
  have hC (i : Fin 2) : payoff privateForecasts τ (fun θ t _ ↦ if t i = θ then 1 else 0) =
      3 / 4 := by
    rw [payoff_signal privateForecasts τ (fun θ t ↦ if t i = θ then 1 else 0)]
    fin_cases i <;> simp [Fintype.sum_bool, sum_pair, privateForecasts, acc] <;> norm_num
  have hD : payoff privateForecasts τ
      (fun θ t _ ↦ if t 0 = θ ∧ t 1 = θ then 1 else 0) = 9 / 16 := by
    rw [payoff_signal privateForecasts τ (fun θ t ↦ if t 0 = θ ∧ t 1 = θ then 1 else 0)]
    simp [Fintype.sum_bool, sum_pair, privateForecasts, acc]; norm_num
  -- the gain of serving one's own forecast
  have hgain (i : Fin 2) : G.deviate (fun i t ↦ t i) privateForecasts τ i (fun t _ ↦ t) -
      G.follow privateForecasts τ i = κ * (3 / 4 - x i) := by
    unfold Game.deviate Game.follow
    rw [← payoff_sub']
    have hcongr := payoff_congr_support privateForecasts τ
      (f := fun θ t a ↦ G.utility i θ (Function.update a i (t i)) - G.utility i θ a)
      (g := fun θ t a ↦ ((if t i = θ then 1 else 0) - (if t i = θ ∧ a 0 = θ then 1 else 0)) -
        (1 - κ) * ((if a 0 = θ then 1 else 0) - (if t i = θ ∧ a 0 = θ then 1 else 0)))
      (fun θ t a ha ↦ by
        have hd := support_diag τ hτ θ t a ha
        obtain ⟨p, q, rfl⟩ := pair_cases t
        obtain ⟨b, c, rfl⟩ := pair_cases a
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd
        subst hd
        fin_cases i <;> cases θ <;> cases p <;> cases q <;> cases b <;>
          simp [G, game, Function.update_apply] <;> ring)
    rw [hcongr, payoff_sub', payoff_sub', payoff_smul, payoff_sub', hC i, hB]
    simp only [x]
    ring
  have hsum : x 0 + x 1 ≤ 9 / 16 + 3 / 4 := by
    rw [← hD, ← hB]
    simp only [x]
    rw [← payoff_add, ← payoff_add]
    refine payoff_mono _ _ fun θ t a ↦ ?_
    by_cases h₀ : t 0 = θ <;> by_cases h₁ : t 1 = θ <;> by_cases h₂ : a 0 = θ <;>
      simp [h₀, h₁, h₂]
  have g0 := Regret.gain_le_maximum G (fun i t ↦ t i) privateForecasts τ 0 (fun t _ ↦ t)
  have g1 := Regret.gain_le_maximum G (fun i t ↦ t i) privateForecasts τ 1 (fun t _ ↦ t)
  rw [hgain] at g0 g1
  rcases le_total (x 0) (x 1) with h | h <;> nlinarith

/-- The matching rule: the common recommendation is the shared private forecast, or one of the
two at random when they differ. -/
def matchRule : Bool → Pair → Law Pair := fun _ t ↦
  (⟨fun a ↦ if a 0 = a 1 then (if t 0 = t 1 then (if a 0 = t 0 then 1 else 0) else 1 / 2) else 0,
    fun a ↦ by split_ifs <;> norm_num,
    by
      unfold mass
      rw [sum_pair]
      obtain ⟨p, q, rfl⟩ := pair_cases t
      cases p <;> cases q <;> simp <;> norm_num⟩ : Law Pair)

theorem outcome_matchRule : Regret.outcome privateForecasts matchRule = commonOutcome := by
  funext θ a
  simp only [Regret.outcome, followCommon, sum_pair, commonOutcome]
  obtain ⟨x, y, rfl⟩ := pair_cases a
  cases θ <;> cases x <;> cases y <;>
    simp [matchRule, commonForecast, privateForecasts, acc, point] <;> norm_num

theorem maximum_matchRule (h0 : 0 < κ) (h1 : κ ≤ 2 / 3) :
    Regret.maximum (game κ h0.le (by linarith)) (fun i t ↦ t i) privateForecasts matchRule ≤
      3 / 32 * κ := by
  rw [Regret.maximum_le_iff]
  intro i d
  simp only [Game.deviate, Game.follow, payoff, Rows.expected, Fintype.sum_bool, sum_pair]
  fin_cases i <;>
    simp [matchRule, privateForecasts, acc, game, Function.update_apply] <;>
    cases d false false <;> cases d false true <;> cases d true false <;> cases d true true <;>
    norm_num <;> nlinarith

/-- **(c)** From common to private forecasts the least regret is exactly `3κ/32`. -/
theorem fixedMinimum_common_to_private (h0 : 0 < κ) (h1 : κ ≤ 2 / 3) :
    Regret.fixedMinimum (game κ h0.le (by linarith)) (fun i t ↦ t i) privateForecasts
      commonOutcome = 3 / 32 * κ := by
  have hb : BddBelow {v | ∃ τ, Regret.outcome privateForecasts τ = commonOutcome ∧
      Regret.maximum (game κ h0.le (by linarith)) (fun i t ↦ t i) privateForecasts τ = v} :=
    ⟨0, by rintro _ ⟨τ, _, rfl⟩; exact Regret.maximum_nonneg _ _ _ τ⟩
  refine le_antisymm ((csInf_le hb ⟨matchRule, outcome_matchRule, rfl⟩).trans
    (maximum_matchRule h0 h1)) (le_csInf ⟨_, matchRule, outcome_matchRule, rfl⟩ ?_)
  rintro _ ⟨τ, hτ, rfl⟩
  exact maximum_ge h0 (by linarith) τ hτ

/-- At `κ = 2/3` the two-action competition game attains `R(ν, μ) = 1/16`. -/
theorem competition_attains_reverse :
    Regret.fixedMinimum (game (2 / 3) (by norm_num) (by norm_num)) (fun i t ↦ t i)
      privateForecasts commonOutcome = cost commonForecast privateForecasts := by
  rw [cost_reverse]
  have := fixedMinimum_common_to_private (κ := 2 / 3) (by norm_num) le_rfl
  rw [this]; norm_num

end Competition
end PrivateForecast
end
