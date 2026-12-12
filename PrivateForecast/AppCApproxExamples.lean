module

public import PrivateForecast.AppCApprox
public import PrivateForecast.Limit

/-!
# Sharpness of the approximate-reproduction bounds

* `UpperExample`: a single agent, a uniform state on a finite set of size `d`, an uninformed
  source and a target that reveals the state. Here `R = 1 - 1/d` and
  `R_ε = (1 - ε) R` for every `ε ∈ [0, 1]`, so the upper bound of Theorem 6.1 is attained for
  every tolerance.
* `ValidConstant C` says that `R_ε ≥ R - C ε` holds for every finite structure with a common
  prior and every `ε ∈ [0, 1]`. Theorem 6.1 gives `ValidConstant 2`; the upper example forces
  `1 ≤ C`. The best universal constant is therefore in `[1, 2]`; its exact value is not
  determined here.
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Approx
open QIS

/-- Expected payoff written through the state–action law. -/
theorem payoff_eq_outcome {Ω T A : Type} [Fintype Ω] [Fintype T] [Fintype A]
    (Q : Information Ω T) (τ : Ω → T → Law A) (f : Ω → A → ℝ) :
    payoff Q τ (fun ω _ a ↦ f ω a) = ∑ x : Ω × A, Regret.outcome Q τ x.1 x.2 * f x.1 x.2 := by
  rw [Fintype.sum_prod_type]
  simp only [payoff, Rows.expected, Regret.outcome, sum_mul, mul_sum]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem payoff_const {Ω T A : Type} [Fintype Ω] [Fintype T] [Fintype A]
    (Q : Information Ω T) (τ : Ω → T → Law A) (c : ℝ) :
    payoff Q τ (fun _ _ _ ↦ c) = c := by
  have h (ω t) : Rows.expected (τ ω t) (fun _ ↦ c) = c := by
    have := (τ ω t).sum_one
    unfold mass at this
    simp only [Rows.expected, ← sum_mul, this, one_mul]
  simp only [payoff, h, ← sum_mul, Q.total, one_mul]

theorem payoff_add {Ω T A : Type} [Fintype Ω] [Fintype T] [Fintype A]
    (Q : Information Ω T) (τ : Ω → T → Law A) (f g : Ω → T → A → ℝ) :
    payoff Q τ (fun ω t a ↦ f ω t a + g ω t a) = payoff Q τ f + payoff Q τ g := by
  simp only [payoff, Rows.expected, mul_add, sum_add_distrib]

theorem payoff_smul {Ω T A : Type} [Fintype Ω] [Fintype T] [Fintype A]
    (Q : Information Ω T) (τ : Ω → T → Law A) (c : ℝ) (f : Ω → T → A → ℝ) :
    payoff Q τ (fun ω t a ↦ c * f ω t a) = c * payoff Q τ f := by
  simp only [payoff, Rows.expected, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem payoff_mono {Ω T A : Type} [Fintype Ω] [Fintype T] [Fintype A]
    (Q : Information Ω T) (τ : Ω → T → Law A) {f g : Ω → T → A → ℝ}
    (h : ∀ ω t a, f ω t a ≤ g ω t a) : payoff Q τ f ≤ payoff Q τ g := by
  unfold payoff Rows.expected
  exact sum_le_sum fun ω _ ↦ sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
    (sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h ω t a) ((τ ω t).nonneg a)) (Q.nonneg ω t)

theorem expected_point' {A : Type} [Fintype A] (a : A) (f : A → ℝ) :
    Rows.expected (point a) f = f a := by
  classical
  simp [Rows.expected, point, ite_mul]

namespace UpperExample

variable (Ω : Type) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

/-- The source signal: none. -/
abbrev Src : Unit → Type := fun _ ↦ Unit
/-- The target signal: the state. -/
abbrev Tgt : Unit → Type := fun _ ↦ Ω
/-- Actions: guess a state, or take the safe action `none`. -/
abbrev Act : Unit → Type := fun _ ↦ Option Ω

theorem card_pos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos

theorem sum_unit_fun {X : Type} [Fintype X] (f : (Unit → X) → ℝ) :
    ∑ a, f a = ∑ x, f (fun _ ↦ x) :=
  (Fintype.sum_equiv (Equiv.funUnique Unit X) _ _ fun _ ↦ by
    congr 1)

/-- Uniform state, uninformative source. -/
def source : Information Ω (Profile (Src)) where
  weight _ _ := 1 / Fintype.card Ω
  nonneg _ _ := by have := card_pos Ω; positivity
  total := by
    have := card_pos Ω
    simp only [sum_const, card_univ, Fintype.card_unique, nsmul_eq_mul]
    field_simp
    simp

/-- Uniform state, revealed to the target. -/
def target : Information Ω (Profile (Tgt Ω)) where
  weight ω t := if t () = ω then 1 / Fintype.card Ω else 0
  nonneg ω t := by have := card_pos Ω; split <;> positivity
  total := by
    have := card_pos Ω
    simp only [sum_unit_fun (X := Ω), sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
      nsmul_eq_mul]
    field_simp

theorem same_prior : (source Ω).prior = (target Ω).prior := by
  funext ω
  simp only [Information.prior, mass, source, target]
  rw [sum_unit_fun (X := Ω)]
  simp

/-- Guessing pays one if correct; the safe action pays `1/d`. -/
def game : Game Unit Ω (Act Ω) where
  utility _ ω a := Option.elim (a ()) (1 / (Fintype.card Ω : ℝ)) fun θ ↦ if θ = ω then 1 else 0
  bounded _ ω a := by
    have := card_pos Ω
    rcases a () with _ | θ
    · refine ⟨by simp only [Option.elim]; positivity, ?_⟩
      simp only [Option.elim]
      rw [div_le_one this]
      exact_mod_cast Fintype.card_pos
    · simp only [Option.elim]; split <;> simp

/-- The source always recommends the safe action. -/
def safe : Ω → Profile (Src) → Law (Profile (Act Ω)) := fun _ _ ↦ point fun _ ↦ none

theorem utility_update (ω : Ω) (a : Profile (Act Ω)) (x : Option Ω) :
    (game Ω).utility () ω (Function.update a () x) =
      Option.elim x (1 / (Fintype.card Ω : ℝ)) fun θ ↦ if θ = ω then 1 else 0 := by
  simp [game]

theorem safe_obedient : (game Ω).Obedient (fun i s ↦ s i) (source Ω) (safe Ω) := by
  intro i r e
  cases i
  have hd := card_pos Ω
  simp only [safe, expected_point', utility_update, Fintype.sum_prod_type, source]
  simp only [show ∀ x : Profile Src, (fun i s ↦ s i : (i : Unit) → Profile Src → Src i) () x = r
    from fun _ ↦ rfl, if_true]
  simp only [sum_const, card_univ, Fintype.card_unique, one_smul]
  rcases e none with _ | θ
  · simp [game]
  · simp only [Option.elim, game, mul_ite, mul_one, mul_zero]
    simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_unique, one_smul]
    rw [nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hd.ne', one_mul]

/-- Every target rule within `ε` of the safe outcome has regret at least `(1 - ε)(1 - 1/d)`. -/
theorem maximum_ge (ε : ℝ) (τ : Ω → Profile (Tgt Ω) → Law (Profile (Act Ω)))
    (hτ : outcomeTV (Regret.outcome (target Ω) τ) (Regret.outcome (source Ω) (safe Ω)) ≤ ε) :
    (1 - ε) * (1 - 1 / Fintype.card Ω) ≤
      Regret.maximum (game Ω) (fun i t ↦ t i) (target Ω) τ := by
  have hd := card_pos Ω
  have hd1 : 1 / (Fintype.card Ω : ℝ) ≤ 1 := by
    rw [div_le_one hd]; exact_mod_cast Fintype.card_pos
  set g : Profile (Act Ω) → ℝ := fun a ↦ if a () = none then 1 else 0
  set m := payoff (target Ω) τ (fun _ _ a ↦ g a)
  -- the deviation "guess the revealed state" earns one
  have hdev : (game Ω).deviate (fun i t ↦ t i) (target Ω) τ () (fun t _ ↦ some t) = 1 := by
    unfold Game.deviate
    rw [← payoff_const (target Ω) τ 1]
    unfold payoff
    refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun t _ ↦ ?_
    by_cases ht : t () = ω
    · congr 1
      refine congrArg _ (funext fun a ↦ ?_)
      simp [utility_update, ht]
    · simp [target, ht]
  -- following earns at most `1 - (1 - 1/d) m`
  have hfol : (game Ω).follow (target Ω) τ () + (1 - 1 / Fintype.card Ω) * m ≤ 1 := by
    unfold Game.follow
    rw [show m = payoff (target Ω) τ (fun _ _ a ↦ g a) from rfl, ← payoff_smul, ← payoff_add]
    refine (payoff_mono _ _ (g := fun _ _ _ ↦ 1) fun ω t a ↦ ?_).trans
      (payoff_const _ _ 1).le
    simp only [game, g]
    rcases a () with _ | θ
    · simp
    · simp only [Option.elim, reduceCtorEq, if_false, mul_zero, add_zero]
      split <;> norm_num
  -- the safe mass is at least `1 - ε`
  have hm : 1 - ε ≤ m := by
    have hsrc : payoff (source Ω) (safe Ω) (fun _ _ a ↦ g a) = 1 := by
      simp only [safe, payoff, expected_point', g, if_true]
      simpa using (source Ω).total
    have hb := test_bound (fun x : Ω × Profile (Act Ω) ↦ Regret.outcome (source Ω) (safe Ω) x.1 x.2)
      (fun x ↦ Regret.outcome (target Ω) τ x.1 x.2) (fun x ↦ g x.2)
      (by
        unfold mass
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, outcome_total, outcome_total])
      (fun x ↦ by simp only [g]; split <;> norm_num) (fun x ↦ by simp only [g]; split <;> norm_num)
    have e1 := payoff_eq_outcome (source Ω) (safe Ω) (fun _ a ↦ g a)
    have e2 := payoff_eq_outcome (target Ω) τ (fun _ a ↦ g a)
    rw [← e1, ← e2, hsrc] at hb
    have : tv (fun x : Ω × Profile (Act Ω) ↦ Regret.outcome (source Ω) (safe Ω) x.1 x.2)
        (fun x ↦ Regret.outcome (target Ω) τ x.1 x.2) ≤ ε := by
      rw [tv_symm]; exact hτ
    linarith
  have hgain := Regret.gain_le_maximum (game Ω) (fun i t ↦ t i) (target Ω) τ ()
    (fun t _ ↦ some t)
  rw [hdev] at hgain
  have : (1 - ε) * (1 - 1 / Fintype.card Ω) ≤ m * (1 - 1 / Fintype.card Ω) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  linarith

/-- The fixed-game value `r_ε(G, σ) ≥ (1 - ε)(1 - 1/d)`. -/
theorem approxMinimum_ge (ε : ℝ) (h0 : 0 ≤ ε) :
    (1 - ε) * (1 - 1 / Fintype.card Ω) ≤
      approxMinimum (game Ω) (fun i t ↦ t i) (target Ω)
        (Regret.outcome (source Ω) (safe Ω)) ε := by
  refine le_approxMinimum _ _ _ _ ⟨fun _ _ ↦ point fun _ ↦ none, ?_⟩ _ (maximum_ge Ω ε)
  have : Regret.outcome (target Ω) (fun _ _ ↦ point fun _ ↦ none) =
      Regret.outcome (source Ω) (safe Ω) := by
    funext ω a
    have h := congrFun (same_prior Ω) ω
    simp only [Information.prior, mass] at h
    simp only [Regret.outcome, safe, ← sum_mul, h]
  rw [this, outcomeTV_self]
  exact h0

theorem maxCard_tgt : maxCard (Tgt Ω) = Fintype.card Ω := by
  simp [maxCard]

/-- `R = 1 - 1/d`. -/
theorem cost_eq : cost (source Ω) (target Ω) = 1 - 1 / Fintype.card Ω := by
  have hd := card_pos Ω
  apply le_antisymm
  · obtain ⟨c, -, C, -, h⟩ := independent_market_bounds (source Ω) (target Ω) (same_prior Ω)
    have h1 := (h 1 one_pos).2
    rw [marketCost_one _ _ (same_prior Ω), maxCard_tgt, pow_one] at h1
    have hL : limitValue (source Ω) (target Ω) ≤ 1 := by
      unfold limitValue; linarith [coverValue_nonneg (𝒞 := Compatible (source Ω) (target Ω))]
    have hL0 := limitValue_nonneg (source Ω) (target Ω)
    have : 0 ≤ 1 - 1 / (Fintype.card Ω : ℝ) := by
      rw [sub_nonneg, div_le_one hd]; exact_mod_cast Fintype.card_pos
    nlinarith
  · rw [← approxCost_zero _ _ (same_prior Ω)]
    have := approxMinimum_ge Ω 0 le_rfl
    rw [sub_zero, one_mul] at this
    exact this.trans (le_approxCost _ _ (same_prior Ω) le_rfl zero_le_one (game Ω) (safe Ω)
      (safe_obedient Ω))

/-- **Sharp upper bound.** `R_ε = (1 - ε) R` for every `ε ∈ [0, 1]`. -/
theorem approxCost_eq (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    approxCost (source Ω) (target Ω) ε = (1 - ε) * cost (source Ω) (target Ω) := by
  apply le_antisymm (approxCost_bounds _ _ (same_prior Ω) h0 h1).2
  rw [cost_eq]
  exact (approxMinimum_ge Ω ε h0).trans
    (le_approxCost _ _ (same_prior Ω) h0 h1 (game Ω) (safe Ω) (safe_obedient Ω))

end UpperExample

theorem tv_law_le_one {A : Type} [Fintype A] (p q : Law A) : tv p q ≤ 1 := by
  have hp := p.sum_one
  have hq := q.sum_one
  unfold mass at hp hq
  unfold tv
  have : ∑ a, |p a - q a| ≤ ∑ a, (p a + q a) := sum_le_sum fun a _ ↦ by
    have := p.nonneg a
    have := q.nonneg a
    rw [abs_le]; constructor <;> linarith
  rw [sum_add_distrib, hp, hq] at this
  linarith

/-- The total-variation distance of two state–action laws is at most the average row
distance of the rules producing them. -/
theorem outcomeTV_le_rows {Ω T A : Type} [Fintype Ω] [Fintype T] [Fintype A]
    (Q : Information Ω T) (τ τ' : Ω → T → Law A) :
    outcomeTV (Regret.outcome Q τ) (Regret.outcome Q τ') ≤
      ∑ θ, ∑ t, Q.weight θ t * tv (τ θ t) (τ' θ t) := by
  unfold outcomeTV tv
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_le_sum fun θ _ ↦ ?_
  simp only [mul_div_assoc', ← sum_div, mul_sum]
  rw [div_le_div_iff_of_pos_right two_pos, sum_comm]
  refine sum_le_sum fun a _ ↦ ?_
  simp only [Regret.outcome, ← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun t _ ↦ ?_))
  rw [abs_mul, abs_of_nonneg (Q.nonneg θ t)]

theorem payoff_point {Ω T A : Type} [Fintype Ω] [Fintype T] [Fintype A]
    (Q : Information Ω T) (f : Ω → T → A) (v : Ω → T → A → ℝ) :
    payoff Q (fun θ t ↦ point (f θ t)) v = ∑ θ, ∑ t, Q.weight θ t * v θ t (f θ t) := by
  simp only [payoff, expected_point']

/-! ### Sharpness of the fixed-game lower bound

Two players and a uniform binary state. Player `0` wants to match player `1`; player `1` is
indifferent. The source is uninformative and recommends `(0, θ)`. In the target, player `0`
observes a signal equal to the state with probability `3/4`, and player `1` observes nothing.
Then `r₀ = 1/4` and `r_ε = 1/4 - 2ε` for `ε ∈ [0, 1/8]`: the factor `2` in the fixed-game
lower bound cannot be improved. -/
namespace ConstantExample

abbrev Act : Fin 2 → Type := fun _ ↦ Bool

/-- Uniform state, no source signal. -/
def source : Information Bool Unit where
  weight _ _ := (1 / 2 : ℝ)
  nonneg _ _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

/-- Player `0` observes the state with accuracy `3/4`. -/
def target : Information Bool Bool where
  weight θ t := if t = θ then (3 / 8 : ℝ) else 1 / 8
  nonneg θ t := by split <;> norm_num
  total := by norm_num [Fintype.sum_bool]

theorem same_prior : source.prior = target.prior := by
  funext θ
  cases θ <;> simp [Information.prior, mass, source, target, Fintype.sum_bool] <;> norm_num

/-- Only player `0` sees the target signal. -/
def obs : (i : Fin 2) → Bool → Bool := fun i t ↦ if i = 0 then t else false

/-- Player `0` is paid for matching player `1`. -/
def game : Game (Fin 2) Bool Act where
  utility i _ a := if i = 0 then (if a 0 = a 1 then 1 else 0) else 0
  bounded i _ a := by split_ifs <;> simp

/-- The source recommendation `(0, θ)`. -/
def rec (θ : Bool) : Profile Act := ![false, θ]

def sourceRule : Bool → Unit → Law (Profile Act) := fun θ _ ↦ point (rec θ)

/-- The prescribed outcome `ω_σ`. -/
abbrev ν : Bool → Profile Act → ℝ := Regret.outcome source sourceRule

theorem source_obedient : game.Obedient (fun _ s ↦ s) source sourceRule := by
  intro i r e
  simp only [sourceRule, expected_point', Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.univ_unit, sum_singleton, if_pos rfl]
  fin_cases i
  · simp only [game, rec, source]
    cases h : e false <;> simp [h] <;> norm_num
  · simp [game]

/-- Exact reproduction: always recommend `(0, θ)`. -/
def exactRule : Bool → Bool → Law (Profile Act) := fun θ _ ↦ point (rec θ)

/-- At `θ = t = 1`, recommend `(0, 0)` instead. -/
def movedRule : Bool → Bool → Law (Profile Act) :=
  fun θ t ↦ point (if θ && t then ![false, false] else rec θ)

theorem outcome_exact : Regret.outcome target exactRule = ν := by
  funext θ a
  simp only [Regret.outcome, exactRule, sourceRule, ← sum_mul]
  congr 1
  cases θ <;> simp [source, target, Fintype.sum_bool] <;> norm_num

theorem gain_exact (d : Bool → Bool → Bool) :
    game.deviate obs target exactRule 0 d - game.follow target exactRule 0 =
      (if d false false = false then 3 / 8 else 1 / 8) +
        (if d true false = true then 3 / 8 else 1 / 8) - 1 / 2 := by
  have h (v : Bool → Bool → Profile Act → ℝ) : payoff target exactRule v =
      ∑ θ, ∑ t, target.weight θ t * v θ t (rec θ) := payoff_point target (fun θ _ ↦ rec θ) v
  simp only [Game.deviate, Game.follow, h, Fintype.sum_bool]
  simp [game, rec, target, obs, Function.update_apply]
  cases d false false <;> cases d true false <;> norm_num

theorem gain_moved (d : Bool → Bool → Bool) :
    game.deviate obs target movedRule 0 d - game.follow target movedRule 0 =
      (if d false false = false then 3 / 8 else 1 / 8) +
        (if d true false = true then 0 else 1 / 8 + 3 / 8) - 7 / 8 := by
  have h (v : Bool → Bool → Profile Act → ℝ) : payoff target movedRule v =
      ∑ θ, ∑ t, target.weight θ t * v θ t (if θ && t then ![false, false] else rec θ) :=
    payoff_point target (fun θ t ↦ if θ && t then ![false, false] else rec θ) v
  simp only [Game.deviate, Game.follow, h, Fintype.sum_bool]
  simp [game, rec, target, obs, Function.update_apply]
  cases d false false <;> cases d true false <;> norm_num

theorem gain_one (τ : Bool → Bool → Law (Profile Act)) (d : Bool → Bool → Bool) :
    game.deviate obs target τ 1 d - game.follow target τ 1 = 0 := by
  simp [Game.deviate, Game.follow, game, payoff, Rows.expected]

/-- Any exact reproduction leaves player `0` a gain of `1/4`. -/
theorem maximum_exact_ge (τ : Bool → Bool → Law (Profile Act))
    (hτ : Regret.outcome target τ = ν) :
    1 / 4 ≤ Regret.maximum game obs target τ := by
  -- `τ` recommends `a 1 = θ` almost surely
  have hzero : ∀ θ t a, a 1 ≠ θ → τ θ t a = 0 := by
    intro θ t a ha
    have h := congrFun (congrFun hτ θ) a
    have hν : ν θ a = 0 := by
      simp only [ν, Regret.outcome, sourceRule, rec, point]
      have : (![false, θ] : Profile Act) ≠ a := fun h ↦ ha (by rw [← h]; rfl)
      simp [this]
    rw [hν, Regret.outcome] at h
    have := (sum_eq_zero_iff_of_nonneg fun t _ ↦ mul_nonneg (target.nonneg θ t)
      ((τ θ t).nonneg a)).mp h t (mem_univ t)
    have hw : 0 < target.weight θ t := by simp only [target]; split <;> norm_num
    exact (mul_eq_zero.mp this).resolve_left hw.ne'
  have hrow (θ t : Bool) (f : Bool → ℝ) :
      Rows.expected (τ θ t) (fun a ↦ f (a 1)) = f θ := by
    have h1 := (τ θ t).sum_one
    unfold mass at h1
    unfold Rows.expected
    calc ∑ a, τ θ t a * f (a 1) = ∑ a, τ θ t a * f θ := sum_congr rfl fun a _ ↦ by
          by_cases ha : a 1 = θ
          · rw [ha]
          · rw [hzero θ t a ha, zero_mul, zero_mul]
      _ = f θ := by rw [← sum_mul, h1, one_mul]
  have hdev : game.deviate obs target τ 0 (fun t _ ↦ t) = 3 / 4 := by
    unfold Game.deviate payoff
    have : ∀ θ t, Rows.expected (τ θ t)
        (fun a ↦ game.utility 0 θ (Function.update a 0 (t))) =
        if t = θ then 1 else 0 := fun θ t ↦ by
      have := hrow θ t (fun b ↦ if t = b then 1 else 0)
      simpa [game, Function.update_apply] using this
    simp only [obs, Fin.isValue, ↓reduceIte, Fintype.sum_bool, target, Bool.false_eq_true,
      Bool.true_eq_false]
    rw [this, this, this, this]
    norm_num
  have hfol : game.follow target τ 0 = 1 / 2 := by
    unfold Game.follow
    rw [payoff_eq_outcome target τ (fun θ a ↦ game.utility 0 θ a), hτ, ν,
      ← payoff_eq_outcome source sourceRule (fun θ a ↦ game.utility 0 θ a)]
    norm_num [payoff, sourceRule, expected_point', game, rec, source]
  have := Regret.gain_le_maximum game obs target τ 0 (fun t _ ↦ t)
  rw [hdev, hfol] at this
  linarith

theorem fixedMinimum_ge : 1 / 4 ≤ Regret.fixedMinimum game obs target ν :=
  le_csInf ⟨_, exactRule, outcome_exact, rfl⟩ (by rintro _ ⟨τ, hτ, rfl⟩; exact maximum_exact_ge τ hτ)

/-- `r_ε ≤ 1/4 - 2ε` for `ε ∈ [0, 1/8]`, by moving mass `ε` at `θ = t = 1`. -/
theorem approxMinimum_le (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 8) :
    approxMinimum game obs target ν ε ≤ 1 / 4 - 2 * ε := by
  set x := 8 / 3 * ε
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by simp only [x]; linarith
  set τ := mixRule x hx0 hx1 exactRule movedRule
  have hclose : outcomeTV (Regret.outcome target τ) ν ≤ ε := by
    rw [← outcome_exact]
    refine (outcomeTV_le_rows target τ exactRule).trans ?_
    have hrow (θ t : Bool) : tv (τ θ t) (exactRule θ t) ≤ if θ && t then x else 0 := by
      have hdiff : ∀ a, τ θ t a - exactRule θ t a = x * (movedRule θ t a - exactRule θ t a) := fun a ↦ by
        simp only [τ, mixRule]; ring
      have htv : tv (τ θ t) (exactRule θ t) = x * tv (movedRule θ t) (exactRule θ t) := by
        unfold tv
        simp only [hdiff, abs_mul, abs_of_nonneg hx0, ← mul_sum]
        ring
      rw [htv]
      by_cases h : (θ && t) = true
      · rw [if_pos h]
        exact (mul_le_mul_of_nonneg_left (tv_law_le_one _ _) hx0).trans (by rw [mul_one])
      · rw [if_neg h]
        have : movedRule θ t = exactRule θ t := by
          simp only [movedRule, exactRule, if_neg h]
        rw [this]
        simp [tv]
    calc ∑ θ, ∑ t, target.weight θ t * tv (τ θ t) (exactRule θ t)
        ≤ ∑ θ : Bool, ∑ t : Bool, target.weight θ t * (if θ && t then x else 0) :=
          sum_le_sum fun θ _ ↦ sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left (hrow θ t) (target.nonneg θ t)
      _ = ε := by simp [Fintype.sum_bool, target, x]; ring
  refine (Approx.approxMinimum_le game obs target ν τ hclose).trans ?_
  rw [Regret.maximum_le_iff]
  intro i d
  fin_cases i
  · have hdev := payoff_mixRule x hx0 hx1 exactRule movedRule target
      (fun ω t a ↦ game.utility 0 ω (Function.update a 0 (d (obs 0 t) (a 0))))
    have hfol := payoff_mixRule x hx0 hx1 exactRule movedRule target (fun ω _ a ↦ game.utility 0 ω a)
    have he := gain_exact d
    have hm := gain_moved d
    simp only [Game.deviate, Game.follow] at he hm ⊢
    simp only [Fin.zero_eta, Fin.isValue]
    rw [hdev, hfol]
    have : (1 - x) * (payoff target exactRule fun ω t a ↦
          game.utility 0 ω (Function.update a 0 (d (obs 0 t) (a 0)))) +
        x * (payoff target movedRule fun ω t a ↦
          game.utility 0 ω (Function.update a 0 (d (obs 0 t) (a 0)))) -
        ((1 - x) * (payoff target exactRule fun ω _ a ↦ game.utility 0 ω a) +
          x * (payoff target movedRule fun ω _ a ↦ game.utility 0 ω a)) =
        (1 - x) * ((payoff target exactRule fun ω t a ↦
          game.utility 0 ω (Function.update a 0 (d (obs 0 t) (a 0)))) -
          (payoff target exactRule fun ω _ a ↦ game.utility 0 ω a)) +
        x * ((payoff target movedRule fun ω t a ↦
          game.utility 0 ω (Function.update a 0 (d (obs 0 t) (a 0)))) -
          (payoff target movedRule fun ω _ a ↦ game.utility 0 ω a)) := by ring
    rw [this, he, hm]
    have hx13 : x ≤ 1 / 3 := by simp only [x]; linarith
    have hxε : x = 8 / 3 * ε := rfl
    cases d false false <;> cases d true false <;> simp <;> nlinarith
  · simp only [Fin.mk_one, Fin.isValue]
    rw [gain_one]
    linarith

/-- **Fixed-game sharpness of the factor `2`.** `r₀ = 1/4` and `r_ε = 1/4 - 2ε` on
`[0, 1/8]`. -/
theorem constant_example :
    game.Obedient (fun _ s ↦ s) source sourceRule ∧
    Regret.fixedMinimum game obs target ν = 1 / 4 ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 8 → approxMinimum game obs target ν ε = 1 / 4 - 2 * ε := by
  have hne (ε : ℝ) (h0 : 0 ≤ ε) :
      ∃ τ : Bool → Bool → Law (Profile Act), outcomeTV (Regret.outcome target τ) ν ≤ ε :=
    ⟨exactRule, by rw [outcome_exact, outcomeTV_self]; exact h0⟩
  have hlow (ε : ℝ) (h0 : 0 ≤ ε) : 1 / 4 - 2 * ε ≤ approxMinimum game obs target ν ε := by
    have := fixedMinimum_le_add game obs target ν (fun θ a ↦ outcome_nonneg _ _ θ a)
      (fun θ ↦ by rw [outcome_row_mass, same_prior]) (hne ε h0)
    linarith [fixedMinimum_ge]
  have hr0 : Regret.fixedMinimum game obs target ν = 1 / 4 := by
    rw [← approxMinimum_zero]
    exact le_antisymm (by simpa using approxMinimum_le 0 le_rfl (by norm_num))
      (by simpa using hlow 0 le_rfl)
  exact ⟨source_obedient, hr0, fun ε h0 h1 ↦
    le_antisymm (approxMinimum_le ε h0 h1) (hlow ε h0)⟩

end ConstantExample

/-- `C` is a valid universal constant in `R_ε ≥ R - C ε`. -/
def ValidConstant (C : ℝ) : Prop :=
  ∀ (I Ω : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω] [DecidableEq Ω]
    (S T : I → Type) [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)),
    P.prior = Q.prior → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → cost P Q - C * ε ≤ approxCost P Q ε

/-- Theorem 6.1 gives the constant `2`. -/
theorem validConstant_two : ValidConstant 2 := by
  intro I Ω _ _ _ _ _ S T _ _ _ _ P Q hprior ε h0 h1
  exact (le_max_right _ _).trans (approxCost_bounds P Q hprior h0 h1).1

/-- Any valid universal constant is at least `1`. -/
theorem one_le_of_validConstant {C : ℝ} (hC : ValidConstant C) : 1 ≤ C := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / (1 - C))
  have hpos : (0 : ℝ) < 1 - C := by linarith
  have hd0 : (0 : ℝ) < d := lt_trans (by positivity) hd
  have hd1 : 0 < d := by exact_mod_cast hd0
  haveI : NeZero d := ⟨hd1.ne'⟩
  have h := hC Unit (Fin d) UpperExample.Src (UpperExample.Tgt (Fin d))
    (UpperExample.source (Fin d)) (UpperExample.target (Fin d)) (UpperExample.same_prior _)
    1 zero_le_one le_rfl
  rw [UpperExample.approxCost_eq _ 1 zero_le_one le_rfl, UpperExample.cost_eq,
    Fintype.card_fin] at h
  -- `1 - 1/d - C ≤ 0` contradicts `d > 1/(1 - C)`
  have : 1 / (1 - C) < d := hd
  rw [div_lt_iff₀ hpos] at this
  have : 1 / (d : ℝ) < 1 - C := by
    rw [div_lt_iff₀ hd0]; linarith
  linarith

end Approx
end PrivateForecast
end
