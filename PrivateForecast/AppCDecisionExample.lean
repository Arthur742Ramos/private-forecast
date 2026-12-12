module

public import PrivateForecast.AppCDecision
public import PrivateForecast.AppCCompetition

/-!
# The vendor example in a three-action game

The structures are the private forecasts `μ` and the common forecast `ν` of the leading example.
Each firm prepares for high demand, prepares for low demand, or stays out (`none`). Preparing for
the realized state pays `1`, preparing for the other state pays `0`, staying out pays `c`.
Under either structure each firm prepares for the state its forecast indicates.

* `bestReply_private`, `bestReply_common`: for `c ≤ 3/4` this is a decision environment, and
  `strict_reply` records strict optimality for `c < 3/4`.
* `forward_lower`, `backward_lower`: for `1/2 ≤ c ≤ 3/4`, every exact reproduction under the
  other structure has regret at least `3/32 · (2c - 1)`.
* `decError_forward_le`, `decError_backward_le`: explicit couplings and kernels give
  `D_i(γ) ≤ 3/64` in both directions.
* `decCost_forward`, `decCost_backward`: `R^dec(μ, ν) = R^dec(ν, μ) = η^dec = 3/64`, attained in
  the game with `c = 3/4`.
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace DecisionExample
open QIS Decision Approx Competition

variable (c : ℝ)

/-- The payoff of the three-action decision problem. -/
def pay (θ : Bool) : Option Bool → ℝ
  | some b => if b = θ then 1 else 0
  | none => c

variable {c}

theorem pay_mem (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (θ : Bool) (a : Option Bool) :
    pay c θ a ∈ Set.Icc (0 : ℝ) 1 := by
  cases a with
  | none => exact ⟨hc0, hc1⟩
  | some b => simp only [pay]; split_ifs <;> norm_num

/-- The game `G_c`. -/
abbrev game (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : Game (Fin 2) Bool (fun _ ↦ Option Bool) :=
  decGame (fun _ ↦ pay c) (fun _ θ a ↦ pay_mem hc0 hc1 θ a)

/-- Prepare for the state the forecast indicates. -/
def recommend : (i : Fin 2) → Bool → Law (Option Bool) := fun _ x ↦ point (some x)

/-- The source rule of the decision environment. -/
abbrev forecastRule : Bool → Pair → Law ((i : Fin 2) → Option Bool) :=
  decRule (S := fun _ : Fin 2 ↦ Bool) recommend

theorem oldLaw_private (i : Fin 2) (θ x : Bool) :
    oldLaw (S := fun _ : Fin 2 ↦ Bool) privateForecasts i θ x = 1 / 2 * acc θ x := by
  unfold oldLaw
  rw [sum_pair]
  fin_cases i <;> cases θ <;> cases x <;> simp [privateForecasts, acc] <;> norm_num

theorem oldLaw_common (i : Fin 2) (θ x : Bool) :
    oldLaw (S := fun _ : Fin 2 ↦ Bool) commonForecast i θ x = 1 / 2 * acc θ x := by
  unfold oldLaw
  rw [sum_pair]
  fin_cases i <;> cases θ <;> cases x <;> simp [commonForecast, acc]

theorem point_ne_zero {A : Type} [Fintype A] {a b : A} (h : point a b ≠ 0) : b = a := by
  classical
  by_contra hne
  apply h
  simp [point, Ne.symm hne]

/-- The expected payoff at an old signal `x` of a fixed action. -/
theorem reply_value (x : Bool) (θx : Bool → ℝ) (hθx : ∀ θ, θx θ = 1 / 2 * acc θ x) (a : Option Bool) :
    ∑ θ, θx θ * pay c θ a =
      match a with
      | some b => if b = x then 3 / 8 else 1 / 8
      | none => c / 2 := by
  rw [Fintype.sum_bool, hθx, hθx]
  cases a with
  | none => cases x <;> simp [pay, acc] <;> ring
  | some b => cases b <;> cases x <;> simp [pay, acc] <;> norm_num

theorem bestReply_of (P : Information Bool Pair) (hP : ∀ i θ x,
    oldLaw (S := fun _ : Fin 2 ↦ Bool) P i θ x = 1 / 2 * acc θ x) (hc1 : c ≤ 3 / 4) :
    BestReply (S := fun _ : Fin 2 ↦ Bool) P (fun _ ↦ pay c) recommend := by
  intro i x a ha d
  have := point_ne_zero ha
  subst this
  rw [reply_value x _ (hP i · x), reply_value x _ (hP i · x)]
  cases d with
  | none => simp; linarith
  | some b => simp; split_ifs <;> norm_num

theorem bestReply_private (hc1 : c ≤ 3 / 4) :
    BestReply (S := fun _ : Fin 2 ↦ Bool) privateForecasts (fun _ ↦ pay c) recommend :=
  bestReply_of _ oldLaw_private hc1

theorem bestReply_common (hc1 : c ≤ 3 / 4) :
    BestReply (S := fun _ : Fin 2 ↦ Bool) commonForecast (fun _ ↦ pay c) recommend :=
  bestReply_of _ oldLaw_common hc1

/-- For `c < 3/4` preparing for the forecast state is strictly optimal under either structure. -/
theorem strict_reply (hc1 : c < 3 / 4) (θx : Bool → ℝ) (x : Bool)
    (hθx : ∀ θ, θx θ = 1 / 2 * acc θ x) (a : Option Bool) (ha : a ≠ some x) :
    ∑ θ, θx θ * pay c θ a < ∑ θ, θx θ * pay c θ (some x) := by
  rw [reply_value x _ hθx, reply_value x _ hθx]
  cases a with
  | none => simp; linarith
  | some b =>
      have : b ≠ x := fun h ↦ ha (h ▸ rfl)
      simp [this]; norm_num

/-! ### Lower bound on the regret of every reproduction -/

theorem expected_prod_point {A : Type} [Fintype A] (f : Fin 2 → A) (g : (Fin 2 → A) → ℝ) :
    Rows.expected (productLaw (A := fun _ ↦ A) fun i ↦ point (f i)) g = g f := by
  classical
  unfold Rows.expected
  rw [sum_eq_single f]
  · simp [productLaw, point]
  · intro a _ ha
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ f i := by
      by_contra h; push Not at h; exact ha (funext h)
    simp only [productLaw]
    rw [prod_eq_zero (mem_univ i) (by simp [point, Ne.symm hi]), zero_mul]
  · simp

theorem prod_point_ne_zero {A : Type} [Fintype A] (f a : Fin 2 → A)
    (h : (productLaw (A := fun _ ↦ A) fun i ↦ point (f i)) a ≠ 0) : a = f := by
  classical
  by_contra ha
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ f i := by
    by_contra h'; push Not at h'; exact ha (funext h')
  apply h
  simp only [productLaw]
  exact prod_eq_zero (mem_univ i) (by simp [point, Ne.symm hi])

/-- Every action profile used by a reproduction on a signal of positive probability is the
profile of recommendations at some source signal of positive probability. -/
theorem support_of_reproduction (P Q : Information Bool Pair)
    (τ : Bool → Pair → Law ((i : Fin 2) → Option Bool))
    (hτ : Regret.outcome Q τ = Regret.outcome P forecastRule) (θ : Bool) (t : Pair)
    (a : (i : Fin 2) → Option Bool) (ht : Q.weight θ t ≠ 0) (ha : τ θ t a ≠ 0) :
    ∃ s : Pair, P.weight θ s ≠ 0 ∧ a = fun i ↦ some (s i) := by
  have hpos : 0 < Regret.outcome Q τ θ a := by
    unfold Regret.outcome
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun t ↦ Q.weight θ t * τ θ t a)
      (fun t _ ↦ mul_nonneg (Q.nonneg θ t) ((τ θ t).nonneg a)) (mem_univ t))
    exact mul_pos (lt_of_le_of_ne (Q.nonneg θ t) (Ne.symm ht))
      (lt_of_le_of_ne ((τ θ t).nonneg a) (Ne.symm ha))
  rw [hτ] at hpos
  unfold Regret.outcome at hpos
  obtain ⟨s, _, hs⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  refine ⟨s, left_ne_zero_of_mul hs, prod_point_ne_zero (fun i ↦ some (s i)) a ?_⟩
  exact right_ne_zero_of_mul hs

/-- Expectations of functions of the state and the action profile are source expectations. -/
theorem payoff_source (P Q : Information Bool Pair)
    (τ : Bool → Pair → Law ((i : Fin 2) → Option Bool))
    (hτ : Regret.outcome Q τ = Regret.outcome P forecastRule)
    (f : Bool → ((i : Fin 2) → Option Bool) → ℝ) :
    payoff Q τ (fun θ _ a ↦ f θ a) = ∑ θ, ∑ s, P.weight θ s * f θ (fun i ↦ some (s i)) := by
  rw [payoff_eq_outcome, hτ, ← payoff_eq_outcome]
  unfold payoff
  refine sum_congr rfl fun θ _ ↦ sum_congr rfl fun s _ ↦ ?_
  simp only [forecastRule, decRule, recommend]
  rw [expected_prod_point (fun i ↦ some (s i))]

/-- Payoffs only see signals of positive probability and actions in the support. -/
theorem payoff_le_of_support {Ω X A : Type} [Fintype Ω] [Fintype X] [Fintype A]
    (P : Information Ω X) (τ : Ω → X → Law A) {f g : Ω → X → A → ℝ}
    (h : ∀ θ x a, P.weight θ x ≠ 0 → τ θ x a ≠ 0 → f θ x a ≤ g θ x a) :
    payoff P τ f ≤ payoff P τ g := by
  unfold payoff Rows.expected
  refine sum_le_sum fun θ _ ↦ sum_le_sum fun x _ ↦ ?_
  by_cases hx : P.weight θ x = 0
  · simp [hx]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ ?_) (P.nonneg θ x)
  by_cases ha : τ θ x a = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (h θ x a hx ha) ((τ θ x).nonneg a)

theorem payoff_eq_of_support {Ω X A : Type} [Fintype Ω] [Fintype X] [Fintype A]
    (P : Information Ω X) (τ : Ω → X → Law A) {f g : Ω → X → A → ℝ}
    (h : ∀ θ x a, P.weight θ x ≠ 0 → τ θ x a ≠ 0 → f θ x a = g θ x a) :
    payoff P τ f = payoff P τ g :=
  le_antisymm (payoff_le_of_support P τ fun θ x a hx ha ↦ (h θ x a hx ha).le)
    (payoff_le_of_support P τ fun θ x a hx ha ↦ (h θ x a hx ha).ge)

theorem payoff_lin {Ω X A : Type} [Fintype Ω] [Fintype X] [Fintype A]
    (P : Information Ω X) (τ : Ω → X → Law A) (α β γ : ℝ) (f g h : Ω → X → A → ℝ) :
    payoff P τ (fun θ x a ↦ α * f θ x a + β * g θ x a + γ * h θ x a) =
      α * payoff P τ f + β * payoff P τ g + γ * payoff P τ h := by
  simp only [payoff, Rows.expected, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Follow the recommendation when it agrees with one's new forecast, otherwise stay out. -/
def stay : Bool → Option Bool → Option Bool := fun y a ↦ if a = some y then a else none

/-- `xᵢ`: the recommendation and the new forecast are both correct. -/
def both (i : Fin 2) (θ : Bool) (t : Pair) (a : (i : Fin 2) → Option Bool) : ℝ :=
  if a i = some θ ∧ t i = θ then 1 else 0

theorem stay_identity (θ α y : Bool) :
    pay c θ (if some α = some y then some α else none) - pay c θ (some α) =
      (1 - 2 * c) * (if some α = some θ ∧ y = θ then 1 else 0) + c * (if y = θ then 1 else 0) +
        (c - 1) * (if some α = some θ then 1 else 0) := by
  cases θ <;> cases α <;> cases y <;> simp [pay] <;> ring

/-- The gain of `stay` is `xᵢ (1 - 2c) + c (Pr{rᵢ = θ} + Pr{tᵢ = θ}) - Pr{rᵢ = θ}`. -/
theorem gain_stay (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (P Q : Information Bool Pair)
    (τ : Bool → Pair → Law ((i : Fin 2) → Option Bool))
    (hτ : Regret.outcome Q τ = Regret.outcome P forecastRule) (i : Fin 2) :
    (game hc0 hc1).deviate (fun i t ↦ t i) Q τ i stay - (game hc0 hc1).follow Q τ i =
      (1 - 2 * c) * payoff Q τ (both i) +
        c * payoff Q τ (fun θ t _ ↦ if t i = θ then 1 else 0) +
        (c - 1) * payoff Q τ (fun θ _ a ↦ if a i = some θ then 1 else 0) := by
  unfold Game.deviate Game.follow
  rw [← payoff_sub', ← payoff_lin]
  refine payoff_eq_of_support Q τ fun θ t a ht ha ↦ ?_
  obtain ⟨s, _, rfl⟩ := support_of_reproduction P Q τ hτ θ t a ht ha
  simp only [game, decGame, Function.update_self, both, stay]
  exact stay_identity θ (s i) (t i)

theorem payoff_signal_correct (Q : Information Bool Pair)
    (hQ : ∀ i θ x, oldLaw (S := fun _ : Fin 2 ↦ Bool) Q i θ x = 1 / 2 * acc θ x)
    (τ : Bool → Pair → Law ((i : Fin 2) → Option Bool)) (i : Fin 2) :
    payoff Q τ (fun θ t _ ↦ if t i = θ then 1 else 0) = 3 / 4 := by
  rw [payoff_signal Q τ (fun θ t ↦ if t i = θ then 1 else 0)]
  have (θ : Bool) := sum_weight_mul (S := fun _ : Fin 2 ↦ Bool) Q i θ
    (fun x ↦ if x = θ then 1 else 0)
  simp only [this, hQ, Fintype.sum_bool]
  simp [acc]; norm_num

/-- A lower bound from `x₀ + x₁ ≤ 21/16`. -/
theorem lower_of_sum (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hc : 1 / 2 ≤ c) (P Q : Information Bool Pair)
    (hQ : ∀ i θ x, oldLaw (S := fun _ : Fin 2 ↦ Bool) Q i θ x = 1 / 2 * acc θ x)
    (τ : Bool → Pair → Law ((i : Fin 2) → Option Bool))
    (hτ : Regret.outcome Q τ = Regret.outcome P forecastRule)
    (hA : ∀ i, payoff Q τ (fun θ _ a ↦ if a i = some θ then 1 else 0) = 3 / 4)
    (hsum : payoff Q τ (both 0) + payoff Q τ (both 1) ≤ 21 / 16) :
    3 / 32 * (2 * c - 1) ≤ Regret.maximum (game hc0 hc1) (fun i t ↦ t i) Q τ := by
  have g0 := Regret.gain_le_maximum (game hc0 hc1) (fun i t ↦ t i) Q τ 0 stay
  have g1 := Regret.gain_le_maximum (game hc0 hc1) (fun i t ↦ t i) Q τ 1 stay
  rw [gain_stay hc0 hc1 P Q τ hτ, payoff_signal_correct Q hQ, hA] at g0 g1
  rcases le_total (payoff Q τ (both 0)) (payoff Q τ (both 1)) with h | h <;> nlinarith

theorem correct_private (i : Fin 2) :
    ∑ θ, ∑ s : Pair, privateForecasts.weight θ s * (if s i = θ then 1 else 0) = 3 / 4 := by
  have (θ : Bool) := sum_weight_mul (S := fun _ : Fin 2 ↦ Bool) privateForecasts i θ
    (fun x ↦ if x = θ then 1 else 0)
  simp only [this, oldLaw_private, Fintype.sum_bool]
  simp [acc]; norm_num

theorem correct_common (i : Fin 2) :
    ∑ θ, ∑ s : Pair, commonForecast.weight θ s * (if s i = θ then 1 else 0) = 3 / 4 := by
  have (θ : Bool) := sum_weight_mul (S := fun _ : Fin 2 ↦ Bool) commonForecast i θ
    (fun x ↦ if x = θ then 1 else 0)
  simp only [this, oldLaw_common, Fintype.sum_bool]
  simp [acc]; norm_num

/-- **From private to common forecasts**, every reproduction has regret at least
`3/32 · (2c - 1)`. -/
theorem forward_lower (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hc : 1 / 2 ≤ c)
    (τ : Bool → Pair → Law ((i : Fin 2) → Option Bool))
    (hτ : Regret.outcome commonForecast τ = Regret.outcome privateForecasts forecastRule) :
    3 / 32 * (2 * c - 1) ≤ Regret.maximum (game hc0 hc1) (fun i t ↦ t i) commonForecast τ := by
  refine lower_of_sum hc0 hc1 hc privateForecasts commonForecast oldLaw_common τ hτ
    (fun i ↦ ?_) ?_
  · rw [payoff_source privateForecasts commonForecast τ hτ (fun θ a ↦ if a i = some θ then 1 else 0)]
    simpa using correct_private i
  · -- on the support the common forecast is a single forecast
    rw [← payoff_add]
    have hle := payoff_le_of_support commonForecast τ
      (f := fun θ t a ↦ both 0 θ t a + both 1 θ t a)
      (g := fun θ t a ↦ (if t 0 = θ then 1 else 0) +
        (if a 0 = some θ ∧ a 1 = some θ then 1 else 0)) (fun θ t a ht _ ↦ by
          have h01 : t 0 = t 1 := by
            by_contra h; apply ht; simp [commonForecast, h]
          simp only [both, ← h01]
          by_cases h0 : t 0 = θ <;> by_cases ha0 : a 0 = some θ <;>
            by_cases ha1 : a 1 = some θ <;> simp [h0, ha0, ha1])
    refine hle.trans (le_of_eq ?_)
    rw [payoff_add, payoff_signal_correct commonForecast oldLaw_common τ 0,
      payoff_source privateForecasts commonForecast τ hτ
        (fun θ a ↦ if a 0 = some θ ∧ a 1 = some θ then 1 else 0)]
    simp [Fintype.sum_bool, sum_pair, privateForecasts, acc]; norm_num

/-- **From common to private forecasts**, every reproduction has regret at least
`3/32 · (2c - 1)`. -/
theorem backward_lower (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hc : 1 / 2 ≤ c)
    (τ : Bool → Pair → Law ((i : Fin 2) → Option Bool))
    (hτ : Regret.outcome privateForecasts τ = Regret.outcome commonForecast forecastRule) :
    3 / 32 * (2 * c - 1) ≤
      Regret.maximum (game hc0 hc1) (fun i t ↦ t i) privateForecasts τ := by
  refine lower_of_sum hc0 hc1 hc commonForecast privateForecasts oldLaw_private τ hτ
    (fun i ↦ ?_) ?_
  · rw [payoff_source commonForecast privateForecasts τ hτ
      (fun θ a ↦ if a i = some θ then 1 else 0)]
    simpa using correct_common i
  · -- on the support both firms receive the same recommendation
    rw [← payoff_add]
    have hle := payoff_le_of_support privateForecasts τ
      (f := fun θ t a ↦ both 0 θ t a + both 1 θ t a)
      (g := fun θ t a ↦ (if t 0 = θ ∧ t 1 = θ then 1 else 0) +
        (if a 0 = some θ then 1 else 0)) (fun θ t a ht ha ↦ by
          obtain ⟨s, hs, rfl⟩ := support_of_reproduction commonForecast privateForecasts τ hτ
            θ t a ht ha
          have h01 : s 0 = s 1 := by
            by_contra h; apply hs; simp [commonForecast, h]
          simp only [both, ← h01]
          by_cases h0 : t 0 = θ <;> by_cases h1 : t 1 = θ <;>
            by_cases hs0 : s 0 = θ <;> simp [h0, h1, hs0])
    refine hle.trans (le_of_eq ?_)
    rw [payoff_add, payoff_source commonForecast privateForecasts τ hτ
        (fun θ a ↦ if a 0 = some θ then 1 else 0),
      payoff_signal privateForecasts τ (fun θ t ↦ if t 0 = θ ∧ t 1 = θ then 1 else 0)]
    simp [Fintype.sum_bool, sum_pair, privateForecasts, commonForecast, acc]; norm_num

/-! ### Upper bound: explicit couplings and kernels -/

/-- The common forecast equals the private ones when they agree and one of them otherwise. -/
def link (s t : Pair) : ℝ := if t 0 = t 1 then pick s (t 0) else 0

theorem link_nonneg (s t : Pair) : 0 ≤ link s t := by
  unfold link pick; split_ifs <;> norm_num

theorem sum_link (s : Pair) : ∑ t, link s t = 1 := by
  rw [sum_pair]
  obtain ⟨p, q, rfl⟩ := pair_cases s
  cases p <;> cases q <;> simp [link, pick] <;> norm_num

theorem sum_private_link (θ : Bool) (t : Pair) :
    ∑ s, privateForecasts.weight θ s * link s t = commonForecast.weight θ t := by
  rw [sum_pair]
  obtain ⟨p, q, rfl⟩ := pair_cases t
  cases θ <;> cases p <;> cases q <;>
    simp [link, pick, privateForecasts, commonForecast, acc] <;> norm_num

/-- The coupling from private to common forecasts. -/
def forward : Coupling privateForecasts commonForecast where
  weight θ s t := privateForecasts.weight θ s * link s t
  nonneg θ s t := mul_nonneg (privateForecasts.nonneg θ s) (link_nonneg s t)
  left θ s := by rw [← mul_sum, sum_link, mul_one]
  right θ t := sum_private_link θ t

/-- The coupling from common to private forecasts. -/
def backward : Coupling commonForecast privateForecasts where
  weight θ s t := privateForecasts.weight θ t * link t s
  nonneg θ s t := mul_nonneg (privateForecasts.nonneg θ t) (link_nonneg t s)
  left θ s := sum_private_link θ s
  right θ t := by rw [← mul_sum, sum_link, mul_one]

/-- The kernel: keep the old forecast and repeat it with probability `13/16`. -/
def ker (x : Bool) : Law (Bool × Bool) where
  weight z := if z = (x, x) then 13 / 16 else if z = (!x, !x) then 0 else 3 / 32
  nonneg z := by split_ifs <;> norm_num
  sum_one := by
    unfold mass
    rw [Fintype.sum_prod_type]
    cases x <;> simp <;> norm_num

/-- The four pattern probabilities of `(θ, old forecast, new forecast)`. -/
def pattern (θ x y : Bool) : ℝ :=
  1 / 2 * (if x = θ ∧ y = θ then 21 / 32 else if x ≠ θ ∧ y ≠ θ then 5 / 32 else 3 / 32)

theorem pairLaw_forward (i : Fin 2) (θ x y : Bool) :
    pairLaw (S := fun _ : Fin 2 ↦ Bool) (T := fun _ : Fin 2 ↦ Bool) forward i θ (x, y) =
      pattern θ x y := by
  unfold pairLaw
  simp only [sum_pair]
  fin_cases i <;> cases θ <;> cases x <;> cases y <;>
    simp [forward, link, pick, privateForecasts, acc, pattern] <;> norm_num

theorem pairLaw_backward (i : Fin 2) (θ x y : Bool) :
    pairLaw (S := fun _ : Fin 2 ↦ Bool) (T := fun _ : Fin 2 ↦ Bool) backward i θ (x, y) =
      pattern θ x y := by
  unfold pairLaw
  simp only [sum_pair]
  fin_cases i <;> cases θ <;> cases x <;> cases y <;>
    simp [backward, link, pick, privateForecasts, acc, pattern] <;> norm_num

theorem tv_pattern (P : Information Bool Pair)
    (hP : ∀ i θ x, oldLaw (S := fun _ : Fin 2 ↦ Bool) P i θ x = 1 / 2 * acc θ x) (i : Fin 2) :
    tv (fun p : Bool × (Bool × Bool) ↦ pattern p.1 p.2.1 p.2.2)
      (fun p ↦ garbled (S := fun _ : Fin 2 ↦ Bool) (T := fun _ : Fin 2 ↦ Bool) P i ker p.1 p.2) =
      3 / 64 := by
  unfold tv garbled
  simp only [hP, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [pattern, ker, acc]
  norm_num [abs_of_nonneg, abs_of_nonpos]

theorem decError_forward_le (i : Fin 2) :
    decError (S := fun _ : Fin 2 ↦ Bool) (T := fun _ : Fin 2 ↦ Bool) forward i ≤ 3 / 64 := by
  refine (decError_le forward i ker).trans (le_of_eq ?_)
  unfold kernelError
  have : (fun p : Bool × (Bool × Bool) ↦
      pairLaw (S := fun _ : Fin 2 ↦ Bool) (T := fun _ : Fin 2 ↦ Bool) forward i p.1 p.2) =
        fun p ↦ pattern p.1 p.2.1 p.2.2 := funext fun p ↦ pairLaw_forward i p.1 p.2.1 p.2.2
  rw [this]
  exact tv_pattern privateForecasts oldLaw_private i

theorem decError_backward_le (i : Fin 2) :
    decError (S := fun _ : Fin 2 ↦ Bool) (T := fun _ : Fin 2 ↦ Bool) backward i ≤ 3 / 64 := by
  refine (decError_le backward i ker).trans (le_of_eq ?_)
  unfold kernelError
  have : (fun p : Bool × (Bool × Bool) ↦
      pairLaw (S := fun _ : Fin 2 ↦ Bool) (T := fun _ : Fin 2 ↦ Bool) backward i p.1 p.2) =
        fun p ↦ pattern p.1 p.2.1 p.2.2 := funext fun p ↦ pairLaw_backward i p.1 p.2.1 p.2.2
  rw [this]
  exact tv_pattern commonForecast oldLaw_common i

/-! ### The decision cost in both directions -/

theorem fixedMinimum_ge {P Q : Information Bool Pair} {v : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (C : Coupling P Q)
    (hlow : ∀ τ, Regret.outcome Q τ = Regret.outcome P forecastRule →
      v ≤ Regret.maximum (game hc0 hc1) (fun i t ↦ t i) Q τ) :
    v ≤ Regret.fixedMinimum (game hc0 hc1) (fun i t ↦ t i) Q
      (Regret.outcome P forecastRule) := by
  refine le_csInf ⟨_, C.rule forecastRule (point fun _ ↦ none),
    funext fun θ ↦ funext fun a ↦ C.rule_preserves_outcome _ _ θ a, rfl⟩ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact hlow τ hτ

/-- **`R^dec(μ, ν) = 3/64`**, attained in the three-action game with `c = 3/4`. -/
theorem decCost_forward :
    decCost (S := fun _ : Fin 2 ↦ Bool) (T := fun _ : Fin 2 ↦ Bool) privateForecasts
        commonForecast = 3 / 64 ∧
      etaDec (S := fun _ : Fin 2 ↦ Bool) (T := fun _ : Fin 2 ↦ Bool) privateForecasts
        commonForecast = 3 / 64 ∧
      Regret.fixedMinimum (game (c := 3 / 4) (by norm_num) (by norm_num)) (fun i t ↦ t i)
        commonForecast (Regret.outcome privateForecasts forecastRule) = 3 / 64 := by
  have h := decCost_eq_of_witness privateForecasts commonForecast same_prior
    (fun _ ↦ pay (3 / 4)) (fun _ θ a ↦ pay_mem (by norm_num) (by norm_num) θ a) recommend
    (bestReply_private le_rfl) forward (v := 3 / 64) ?_ decError_forward_le
  · exact h
  · exact fixedMinimum_ge (c := 3 / 4) (by norm_num) (by norm_num) forward
      (fun τ hτ ↦ (by norm_num : (3 / 64 : ℝ) = 3 / 32 * (2 * (3 / 4) - 1)).le.trans
        (forward_lower (by norm_num) (by norm_num) (by norm_num) τ hτ))

/-- **`R^dec(ν, μ) = 3/64`**, attained in the same game. -/
theorem decCost_backward :
    decCost (S := fun _ : Fin 2 ↦ Bool) (T := fun _ : Fin 2 ↦ Bool) commonForecast
        privateForecasts = 3 / 64 ∧
      etaDec (S := fun _ : Fin 2 ↦ Bool) (T := fun _ : Fin 2 ↦ Bool) commonForecast
        privateForecasts = 3 / 64 ∧
      Regret.fixedMinimum (game (c := 3 / 4) (by norm_num) (by norm_num)) (fun i t ↦ t i)
        privateForecasts (Regret.outcome commonForecast forecastRule) = 3 / 64 := by
  have h := decCost_eq_of_witness commonForecast privateForecasts same_prior.symm
    (fun _ ↦ pay (3 / 4)) (fun _ θ a ↦ pay_mem (by norm_num) (by norm_num) θ a) recommend
    (bestReply_common le_rfl) backward (v := 3 / 64) ?_ decError_backward_le
  · exact h
  · exact fixedMinimum_ge (c := 3 / 4) (by norm_num) (by norm_num) backward
      (fun τ hτ ↦ (by norm_num : (3 / 64 : ℝ) = 3 / 32 * (2 * (3 / 4) - 1)).le.trans
        (backward_lower (by norm_num) (by norm_num) (by norm_num) τ hτ))

end DecisionExample
end PrivateForecast
end
