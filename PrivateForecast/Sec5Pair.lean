module

public import PrivateForecast.Sec5Basic

/-!
# Pair-forecast contracts (Proposition 5.1)
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

namespace Sec5

/-- A player's action in the pair-forecast game: one forecast vector or a pair of them. -/
abbrev PairAct (n : ℕ) := (Fin n → Bool) ⊕ ((Fin n → Bool) × (Fin n → Bool))

/-- The accuracy `acc(y) = (1/n) #{k : yᵏ = θᵏ}` of a forecast vector. -/
def accuracy {n : ℕ} (y θ : Fin n → Bool) : ℝ := (1 / n : ℝ) * ∑ k, if y k = θ k then 1 else 0

theorem accuracy_mem {n : ℕ} (y θ : Fin n → Bool) : accuracy y θ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold accuracy
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ ∑ k, (if y k = θ k then (1 : ℝ) else 0) := sum_nonneg fun k _ ↦ (ind_mem _).1
  have h1 : ∑ k, (if y k = θ k then (1 : ℝ) else 0) ≤ n := by
    calc _ ≤ ∑ _k : Fin n, (1 : ℝ) := sum_le_sum fun k _ ↦ (ind_mem _).2
      _ = n := by simp
  refine ⟨by positivity, ?_⟩
  rw [one_div, inv_mul_le_iff₀ hn', mul_one]; exact h1

/-- `ϵ⋆ = (2α - 1) d / 4`. -/
def epsStar (α d : ℝ) : ℝ := (2 * α - 1) * d / 4

/-- `b_n = exp(-2 n ϵ⋆²)`. -/
def bn (α d : ℝ) (n : ℕ) : ℝ := Real.exp (-2 * n * epsStar α d ^ 2)

theorem bn_pos (α d : ℝ) (n : ℕ) : 0 < bn α d n := Real.exp_pos _

theorem bn_le_one (α d : ℝ) (n : ℕ) : bn α d n ≤ 1 := by
  unfold bn
  rw [Real.exp_le_one_iff]
  have : 0 ≤ (n : ℝ) * epsStar α d ^ 2 := by positivity
  linarith

theorem bn_lt_one {α d : ℝ} (h : epsStar α d ≠ 0) {n : ℕ} (hn : 0 < n) : bn α d n < 1 := by
  unfold bn
  have : 0 < (n : ℝ) * epsStar α d ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  calc Real.exp (-2 * n * epsStar α d ^ 2) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/-- The pair-forecast payment: a single forecast `y` earns `b + b (1 - b) acc(y)`; a pair
`(y, y')` earns `1` if `d_H(y, y') ≥ d n` and both accuracies are at least `α - ϵ⋆`. -/
def pairPay (α d : ℝ) {n : ℕ} : PairAct n → (Fin n → Bool) → ℝ
  | .inl y, θ => bn α d n + bn α d n * (1 - bn α d n) * accuracy y θ
  | .inr (y, y'), θ =>
      if d * n ≤ (hammingDist y y' : ℝ) ∧ α - epsStar α d ≤ accuracy y θ ∧
        α - epsStar α d ≤ accuracy y' θ then 1 else 0

/-- **Proposition 5.1, payments in `[0, 1]`.** -/
theorem pairPay_mem (α d : ℝ) {n : ℕ} (a : PairAct n) (θ : Fin n → Bool) :
    pairPay α d a θ ∈ Set.Icc (0 : ℝ) 1 := by
  rcases a with y | ⟨y, y'⟩
  · have hb0 := (bn_pos α d n).le
    have hb1 := bn_le_one α d n
    have ha := accuracy_mem y θ
    simp only [pairPay, Set.mem_Icc]
    have h1 : 0 ≤ bn α d n * (1 - bn α d n) := mul_nonneg hb0 (by linarith)
    constructor
    · have := mul_nonneg h1 ha.1; linarith
    · have : bn α d n * (1 - bn α d n) * accuracy y θ ≤ bn α d n * (1 - bn α d n) :=
        mul_le_of_le_one_right h1 ha.2
      nlinarith
  · simp only [pairPay]; exact ind_mem _

/-- The `n`-market pair-forecast game `G_n`. -/
def pairGame (I : Type) (α d : ℝ) (n : ℕ) : Game I (Fin n → Bool) (fun _ ↦ PairAct n) where
  utility i θ a := pairPay α d (a i) θ
  bounded i θ a := pairPay_mem α d (a i) θ

/-- **Proposition 5.1, no payoff externalities.** Each payoff depends only on the state and on
the player's own action. -/
theorem pairGame_no_externalities (I : Type) (α d : ℝ) (n : ℕ) (i : I) (θ : Fin n → Bool)
    (a a' : I → PairAct n) (h : a i = a' i) :
    (pairGame I α d n).utility i θ a = (pairGame I α d n).utility i θ a' := by
  simp [pairGame, h]

/-! ### Conditional expectations given the own signal vector -/

section Conditional
variable {α : ℝ} {n : ℕ}

/-- Conditional expected payment given the own signal vector `r`. -/
def condPay (α d : ℝ) (r : Fin n → Bool) (a : PairAct n) : ℝ :=
  ∑ θ, Brier.weight α r θ * pairPay α d a θ

theorem cw_nonneg' (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (r : Fin n → Bool) (k : Fin n) (y : Bool) :
    0 ≤ Brier.cw α r k y := Brier.cw_nonneg hα0 hα1 r k y

theorem weight_nonneg (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (r θ : Fin n → Bool) :
    0 ≤ Brier.weight α r θ :=
  prod_nonneg fun k _ ↦ Brier.cw_nonneg hα0 hα1 r k _

/-- Expected accuracy: `α - (2α - 1) d_H(y, r) / n`. -/
theorem cond_accuracy (hn : 0 < n) (r y : Fin n → Bool) :
    ∑ θ, Brier.weight α r θ * accuracy y θ = α - (2 * α - 1) * hammingDist y r / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold accuracy
  simp_rw [Finset.mul_sum, mul_left_comm _ (1 / (n : ℝ))]
  rw [Finset.sum_comm]
  have hk : ∀ k, ∑ θ, Brier.weight α r θ * (if y k = θ k then (1 : ℝ) else 0) =
      α - (2 * α - 1) * (if y k ≠ r k then 1 else 0) := by
    intro k
    have := Brier.sum_prod_mul_coord (Brier.cw α r) (Brier.cw_sum r) k
      (fun z ↦ if y k = z then (1 : ℝ) else 0)
    unfold Brier.weight
    rw [this, Fintype.sum_bool]
    unfold Brier.cw
    cases hy : y k <;> cases hr : r k <;> simp <;> ring
  have hk' : ∀ k, ∑ θ, (1 / (n : ℝ)) * (Brier.weight α r θ * (if y k = θ k then (1 : ℝ) else 0)) =
      (1 / n) * (α - (2 * α - 1) * (if y k ≠ r k then 1 else 0)) := by
    intro k; rw [← Finset.mul_sum, hk]
  simp_rw [hk']
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hd : ∑ k, (if y k ≠ r k then (1 : ℝ) else 0) = hammingDist y r := by
    rw [hammingDist, Finset.natCast_card_filter]
  rw [hd]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem condPay_single (hn : 0 < n) (d : ℝ) (r y : Fin n → Bool) :
    condPay α d r (.inl y) =
      bn α d n + bn α d n * (1 - bn α d n) * (α - (2 * α - 1) * hammingDist y r / n) := by
  unfold condPay
  simp only [pairPay, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Brier.weight_sum, one_mul]
  rw [← cond_accuracy hn r y, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun θ _ ↦ ?_
  ring

/-- A forecast vector at Hamming distance at least `d n / 2` from the own signal vector reaches
accuracy `α - ϵ⋆` with conditional probability at most `b_n`. -/
theorem cond_far_tail (h1 : 1 / 2 < α) (h2 : α < 1) (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d)
    (r z : Fin n → Bool) (hz : d * n / 2 ≤ (hammingDist z r : ℝ)) :
    ∑ θ, Brier.weight α r θ * (if α - epsStar α d ≤ accuracy z θ then 1 else 0) ≤
      bn α d n := by
  have hα0 : 0 ≤ α := by linarith
  have hα1 : α ≤ 1 := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have heps : 0 ≤ epsStar α d := by
    unfold epsStar
    have : 0 ≤ 2 * α - 1 := by linarith
    positivity
  have hH := hoeffding_average (X := fun _ ↦ Bool) hn (Brier.cw α r)
    (Brier.cw_nonneg hα0 hα1 r) (Brier.cw_sum r) (fun k y ↦ if z k = y then (1 : ℝ) else 0)
    (fun k y ↦ ind_mem _) heps
  refine le_trans (sum_le_sum fun θ _ ↦ ?_) hH
  unfold Brier.weight
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun k _ ↦ Brier.cw_nonneg hα0 hα1 r k _)
  by_cases hacc : α - epsStar α d ≤ accuracy z θ
  · simp only [hacc, ↓reduceIte]
    suffices hc : epsStar α d ≤ (1 / n : ℝ) * ∑ k, ((if z k = θ k then (1 : ℝ) else 0) -
        ∑ y, Brier.cw α r k y * (if z k = y then 1 else 0)) from
      le_of_eq (ite_eq_left_iff.mpr (fun h ↦ absurd hc h)).symm
    have hmean := cond_accuracy (α := α) hn r z
    have hsplit : (1 / n : ℝ) * ∑ k, ((if z k = θ k then (1 : ℝ) else 0) -
        ∑ y, Brier.cw α r k y * (if z k = y then 1 else 0)) =
        accuracy z θ - ∑ θ, Brier.weight α r θ * accuracy z θ := by
      rw [Finset.sum_sub_distrib, mul_sub]
      congr 1
      have hk : ∀ k, ∑ y, Brier.cw α r k y * (if z k = y then (1 : ℝ) else 0) =
          ∑ θ, Brier.weight α r θ * (if z k = θ k then 1 else 0) := by
        intro k
        exact (Brier.sum_prod_mul_coord (Brier.cw α r) (Brier.cw_sum r) k
          (fun y ↦ if z k = y then (1 : ℝ) else 0)).symm
      simp_rw [hk]
      unfold accuracy
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun θ _ ↦ sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, hmean]
    have : (2 * α - 1) * (d * n / 2) ≤ (2 * α - 1) * hammingDist z r :=
      mul_le_mul_of_nonneg_left hz (by linarith)
    have e1 : (2 * α - 1) * hammingDist z r / n ≥ (2 * α - 1) * d / 2 := by
      rw [ge_iff_le, le_div_iff₀ hn']; nlinarith
    unfold epsStar at hacc ⊢
    linarith
  · simp only [hacc, ↓reduceIte]; split_ifs <;> norm_num

/-- A pair pays at most `b_n` in conditional expectation. -/
theorem condPay_pair_le (h1 : 1 / 2 < α) (h2 : α < 1) (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d)
    (r y y' : Fin n → Bool) : condPay α d r (.inr (y, y')) ≤ bn α d n := by
  have hα0 : 0 ≤ α := by linarith
  have hα1 : α ≤ 1 := by linarith
  unfold condPay
  by_cases hfar : d * n ≤ (hammingDist y y' : ℝ)
  · have htri : (hammingDist y y' : ℝ) ≤ hammingDist y r + hammingDist y' r := by
      have := hammingDist_triangle y r y'
      rw [hammingDist_comm r y'] at this
      exact_mod_cast this
    by_cases hy : d * n / 2 ≤ (hammingDist y r : ℝ)
    · refine le_trans (sum_le_sum fun θ _ ↦ ?_) (cond_far_tail h1 h2 hn hd r y hy)
      refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hα0 hα1 r θ)
      simp only [pairPay]
      split_ifs with ha hb <;> first | exact absurd ha.2.1 hb | norm_num
    · have hy' : d * n / 2 ≤ (hammingDist y' r : ℝ) := by push Not at hy; linarith
      refine le_trans (sum_le_sum fun θ _ ↦ ?_) (cond_far_tail h1 h2 hn hd r y' hy')
      refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hα0 hα1 r θ)
      simp only [pairPay]
      split_ifs with ha hb <;> first | exact absurd ha.2.2 hb | norm_num
  · have : ∀ θ, pairPay α d (n := n) (.inr (y, y')) θ = 0 := by
      intro θ; simp only [pairPay]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hfar
    simp only [this, mul_zero, sum_const_zero]
    exact (bn_pos α d n).le

/-- **Proposition 5.1, strict optimality (conditional form).** Given the own signal vector
`r`, submitting `r` as a single forecast earns strictly more in conditional expectation than
any other action. -/
theorem condPay_truthful_strict (h1 : 1 / 2 < α) (h2 : α < 1) (hn : 0 < n) {d : ℝ} (hd : 0 < d)
    (r : Fin n → Bool) (a : PairAct n) (ha : a ≠ .inl r) :
    condPay α d r a < condPay α d r (.inl r) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have heps : epsStar α d ≠ 0 := by
    unfold epsStar; have : 0 < 2 * α - 1 := by linarith
    positivity
  have hb0 := bn_pos α d n
  have hb1 := bn_lt_one heps hn
  have hbb : 0 < bn α d n * (1 - bn α d n) := mul_pos hb0 (by linarith)
  rw [condPay_single hn d r r, hammingDist_self]
  simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero]
  rcases a with y | ⟨y, y'⟩
  · rw [condPay_single hn d r y]
    have hyr : y ≠ r := fun h ↦ ha (by rw [h])
    have hpos : (0 : ℝ) < hammingDist y r := by exact_mod_cast hammingDist_pos.mpr hyr
    have : 0 < (2 * α - 1) * hammingDist y r / n := by
      have : 0 < 2 * α - 1 := by linarith
      positivity
    have := mul_lt_mul_of_pos_left (show α - (2 * α - 1) * hammingDist y r / n < α by linarith)
      hbb
    linarith
  · have := condPay_pair_le h1 h2 hn hd.le r y y'
    have : 0 < bn α d n * (1 - bn α d n) * α := mul_pos hbb (by linarith)
    linarith

end Conditional

/-! ### General facts for both contracts -/

section General
variable {I : Type} [Fintype I] [DecidableEq I]
  {P Q : Information Bool (Profile (fun _ : I ↦ Bool))}

/-- Conditional weight of the state vector given the own signal vector under `μ^{⊗n}`. -/
theorem cond_weight {α : ℝ} (hP : IsBinary P α) (n : ℕ) (i : I) (r θ : Fin n → Bool) :
    ∑ s : Profile (fun _ : I ↦ Fin n → Bool), (if s i = r then (power P n).weight θ s else 0) =
      (1 / 2 : ℝ) ^ n * Brier.weight α r θ := by
  have h1 : ∀ s : Profile (fun _ : I ↦ Fin n → Bool),
      (if s i = r then (power P n).weight θ s else 0) =
      ∏ k, (if market s k i = r k then P.weight (θ k) (market s k) else 0) := by
    intro s
    by_cases h : s i = r
    · simp only [h, ↓reduceIte]
      show ∏ k, P.weight (θ k) (market s k) = _
      refine prod_congr rfl fun k _ ↦ ?_
      simp [market, h]
    · simp only [h, ↓reduceIte]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp h
      exact (Finset.prod_eq_zero (mem_univ k) (by simp [market, hk])).symm
  simp_rw [h1]
  rw [sum_prod_market (fun k (x : Profile (fun _ : I ↦ Bool)) ↦
    if x i = r k then P.weight (θ k) x else 0)]
  simp_rw [hP i]
  unfold Brier.weight Brier.cw
  rw [show (1 / 2 : ℝ) ^ n = ∏ _k : Fin n, (1 / 2 : ℝ) by simp, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  cases r k <;> cases θ k <;> norm_num <;> ring

/-- Conditional expectations under `μ^{⊗n}` given player `i`'s signal vector `r`. -/
theorem source_cond {α : ℝ} (hP : IsBinary P α) (n : ℕ) (i : I) (r : Fin n → Bool)
    (f : (Fin n → Bool) → ℝ) :
    ∑ θ, ∑ s : Profile (fun _ : I ↦ Fin n → Bool),
        (if s i = r then (power P n).weight θ s else 0) * f θ =
      (1 / 2 : ℝ) ^ n * ∑ θ, Brier.weight α r θ * f θ := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun θ _ ↦ ?_
  rw [← Finset.sum_mul, cond_weight hP n i r θ, mul_assoc]

/-- Under `μ^{⊗n}` each forecast vector has accuracy at most `α - ϵ` with probability at most
`exp(-2 n ϵ²)`. -/
theorem power_accuracy_tail {α : ℝ} (hP : IsBinary P α) {n : ℕ} (hn : 0 < n) (i : I) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∑ θ, ∑ s : Profile (fun _ : I ↦ Fin n → Bool), (power P n).weight θ s *
      (if accuracy (s i) θ ≤ α - ε then 1 else 0) ≤ Real.exp (-2 * n * ε ^ 2) := by
  let f : Bool × Profile (fun _ : I ↦ Bool) → ℝ := fun p ↦ if p.2 i = p.1 then 1 else 0
  have hmean : mean P f = α := by
    unfold mean
    have : ∀ ω, ∑ x, P.weight ω x * f (ω, x) = α / 2 := by
      intro ω
      have := hP i ω ω
      simp only [↓reduceIte] at this
      rw [← this]
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [f]; split_ifs <;> simp
    simp only [this, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]; ring
  have h := power_tail_lower P hn f (fun p ↦ ind_mem _) hε
  rw [hmean] at h
  exact h

variable {Act : I → Type} [∀ i, Fintype (Act i)] [∀ i, Nonempty (Act i)]

/-- The minimal regret of a source outcome is at most `R_n`. -/
theorem fixedMinimum_le_marketCost [Nonempty I] (hprior : P.prior = Q.prior) {n : ℕ}
    (G : Game I (Fin n → Bool) Act)
    (σ : (Fin n → Bool) → Profile (fun _ : I ↦ Fin n → Bool) → Law ((i : I) → Act i))
    (hσ : G.Obedient (fun i s ↦ s i) (power P n) σ) :
    Regret.fixedMinimum G (fun i t ↦ t i) (power Q n) (Regret.outcome (power P n) σ) ≤
      marketCost P Q n :=
  (Regret.R_isGreatest_minima (power P n) (power Q n) (power_prior_eq hprior n)).2
    (Regret.minimum_mem G (power P n) (power Q n) _ _ σ hσ)

/-- A lower bound on the regret of every exact reproduction bounds the minimal regret. -/
theorem le_fixedMinimum [Nonempty I] (hprior : P.prior = Q.prior) {n : ℕ}
    (G : Game I (Fin n → Bool) Act)
    (σ : (Fin n → Bool) → Profile (fun _ : I ↦ Fin n → Bool) → Law ((i : I) → Act i))
    {v : ℝ} (h : ∀ τ, Comparison.sameOutcome (power P n) (power Q n) σ τ →
      v ≤ Regret.maximum G (fun i t ↦ t i) (power Q n) τ) :
    v ≤ Regret.fixedMinimum G (fun i t ↦ t i) (power Q n) (Regret.outcome (power P n) σ) := by
  classical
  apply le_csInf
  · let C := independentCoupling (power P n) (power Q n) (power_prior_eq hprior n) uniform
    let fa : Law ((i : I) → Act i) := point (fun i ↦ Classical.arbitrary (Act i))
    exact ⟨_, C.rule σ fa, funext fun ω ↦ funext fun a ↦ C.rule_preserves_outcome σ fa ω a, rfl⟩
  · rintro w ⟨τ, hτ, rfl⟩
    exact h τ (fun ω a ↦ congrFun (congrFun hτ ω) a)

theorem tendsto_exp_neg (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(c * n))) atTop (𝓝 0) := by
  have : Tendsto (fun n : ℕ ↦ -(c * (n : ℝ))) atTop atBot := by
    simpa [neg_mul] using tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith : -c < 0)
  exact Real.tendsto_exp_atBot.comp this

/-- Squeeze: if `f n ≤ g n ≤ L` for `n ≥ 1` and `f n → L`, then `g n → L`. -/
theorem tendsto_squeeze {f g : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L))
    (hlow : ∀ n, 0 < n → f n ≤ g n) (hup : ∀ n, 0 < n → g n ≤ L) : Tendsto g atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hf tendsto_const_nhds
    (by filter_upwards [eventually_gt_atTop 0] with n hn using hlow n hn)
    (by filter_upwards [eventually_gt_atTop 0] with n hn using hup n hn)

end General

/-! ### Proposition 5.1 under `μ^{⊗n}` and `ν^{⊗n}` -/

section Pair
variable {I : Type} [Fintype I] [DecidableEq I]
  (P Q : Information Bool (Profile (fun _ : I ↦ Bool)))

/-- The truthful source rule: every player submits its own forecast vector as a single
forecast. -/
def truthRule (n : ℕ) :
    (Fin n → Bool) → Profile (fun _ : I ↦ Fin n → Bool) → Law (I → PairAct n) :=
  pointRule (fun s j ↦ .inl (s j))

variable {P Q}

/-- **Proposition 5.1, strict optimality of truthful submission under `μ^{⊗n}`.** At every
own signal vector `r`, submitting `r` as a single forecast earns strictly more (in expectation
over `μ^{⊗n}` restricted to `{s_i = r}`) than any other action. -/
theorem pair_truthful_strict {α d : ℝ} (hP : IsBinary P α) (h1 : 1 / 2 < α) (h2 : α < 1)
    {n : ℕ} (hn : 0 < n) (hd : 0 < d) (i : I) (r : Fin n → Bool) (a : PairAct n)
    (ha : a ≠ .inl r) :
    ∑ θ, ∑ s : Profile (fun _ : I ↦ Fin n → Bool),
        (if s i = r then (power P n).weight θ s else 0) * pairPay α d a θ <
      ∑ θ, ∑ s : Profile (fun _ : I ↦ Fin n → Bool),
        (if s i = r then (power P n).weight θ s else 0) * pairPay α d (.inl r) θ := by
  rw [source_cond hP n i r, source_cond hP n i r]
  exact mul_lt_mul_of_pos_left (condPay_truthful_strict h1 h2 hn hd r a ha) (by positivity)

/-- Truthful submission is a Bayes correlated equilibrium (obedience) of `G_n` under
`μ^{⊗n}`. -/
theorem pair_obedient {α d : ℝ} (hP : IsBinary P α) (h1 : 1 / 2 < α) (h2 : α < 1)
    {n : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (pairGame I α d n).Obedient (fun i s ↦ s i) (power P n) (truthRule (I := I) n) := by
  unfold Game.Obedient
  intro i r e
  beta_reduce
  calc _ = ∑ x : (Fin n → Bool) × Profile (fun _ : I ↦ Fin n → Bool),
        (if x.2 i = r then (power P n).weight x.1 x.2 else 0) * pairPay α d (e (.inl r)) x.1 :=
        Finset.sum_congr rfl fun x _ ↦ by
          by_cases h : x.2 i = r <;> simp [h, truthRule, pointRule, expected_point, pairGame]
    _ ≤ ∑ x : (Fin n → Bool) × Profile (fun _ : I ↦ Fin n → Bool),
        (if x.2 i = r then (power P n).weight x.1 x.2 else 0) * pairPay α d (.inl r) x.1 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        by_cases he : e (.inl r) = .inl r
        · rw [he]
        · exact (pair_truthful_strict hP h1 h2 hn hd i r _ he).le
    _ = _ := Finset.sum_congr rfl fun x _ ↦ by
          by_cases h : x.2 i = r <;> simp [h, truthRule, pointRule, expected_point, pairGame]

end Pair

/-! ### Proposition 5.1: regret of exact reproductions -/

section PairRegret
variable {I : Type} [Fintype I] [DecidableEq I]
  {P Q : Information Bool (Profile (fun _ : I ↦ Bool))}

theorem prior_eq_of_binary [Nonempty I] {α : ℝ} (hP : IsBinary P α) (hQ : IsBinary Q α) :
    P.prior = Q.prior :=
  funext fun θ ↦ by rw [hP.prior (Classical.arbitrary I) θ, hQ.prior (Classical.arbitrary I) θ]

theorem maxBad_pos [Nonempty I] (hprior : P.prior = Q.prior) (hH : (minimalBad P Q).Nonempty) :
    0 < maxBad P Q := by
  obtain ⟨E, hE⟩ := hH
  have hEne : E.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact ((mem_minimalBad P Q).mp hE).1 (compatible_empty P Q hprior)
  exact lt_of_lt_of_le hEne.card_pos (card_le_maxBad P Q hE)

theorem dist_pos [Nonempty I] (hprior : P.prior = Q.prior)
    (hglue : ∀ E, LawsAgree P Q E → Compatible P Q E) (hH : (minimalBad P Q).Nonempty) :
    0 < dist P Q := by
  unfold dist
  have := Delta_pos P Q hglue hH
  have : (0 : ℝ) < maxBad P Q := by exact_mod_cast maxBad_pos hprior hH
  positivity

/-- The deviation of the proof: on a single recommendation `y`, submit the pair `(y, t_i)`. -/
def pairDeviation {n : ℕ} (t : Fin n → Bool) : PairAct n → PairAct n :=
  Sum.elim (fun y ↦ .inr (y, t)) .inr

/-- **Proposition 5.1, regret lower bound** (sharpened constant). Let `d = ∆ / (2 max |E|)`.
Every exact reproduction `τ` under `ν^{⊗n}` of the truthful outcome of the pair-forecast game
has regret (maximal gain over players and private deviations
`New i → Act i → Act i`) at least `L - 2|𝓗| e^{-n∆²/8} - 4 b_n`. -/
theorem pair_regret_ge [Nonempty I] {α : ℝ} (hP : IsBinary P α) (hQ : IsBinary Q α)
    (h1 : 1 / 2 < α) {n : ℕ} (hn : 0 < n)
    (τ : (Fin n → Bool) → Profile (fun _ : I ↦ Fin n → Bool) → Law (I → PairAct n))
    (hτ : Comparison.sameOutcome (power P n) (power Q n) (truthRule (I := I) n) τ) :
    limitValue P Q - 2 * (minimalBad P Q).card * Real.exp (-(n * Delta P Q ^ 2 / 8)) -
        4 * bn α (dist P Q) n ≤
      Regret.maximum (pairGame I α (dist P Q) n) (fun i t ↦ t i) (power Q n) τ := by
  set d := dist P Q with hd
  set G := pairGame I α d n with hG
  set b := bn α d n with hb
  have hprior := prior_eq_of_binary hP hQ
  have hinj : Function.Injective (fun (s : Profile (fun _ : I ↦ Fin n → Bool)) (j : I) ↦
      (Sum.inl (s j) : PairAct n)) :=
    fun s s' h ↦ funext fun j ↦ Sum.inl_injective (congrFun h j)
  obtain ⟨Γ, hΓ⟩ := reproduction_coupling (power P n) (power Q n) _ hinj τ hτ
  obtain ⟨i, hi⟩ := exists_far_player P Q hprior hn Γ
  have hε : 0 ≤ epsStar α d := by
    unfold epsStar
    have : 0 ≤ 2 * α - 1 := by linarith
    have := dist_nonneg P Q
    positivity
  have hdev : G.deviate (fun i t ↦ t i) (power Q n) τ i pairDeviation =
      cexp Γ (fun θ s t ↦ pairPay α d (.inr (s i, t i)) θ) := by
    unfold Game.deviate payoff cexp
    refine sum_congr rfl fun θ _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hΓ θ t]
    refine sum_congr rfl fun s _ ↦ ?_
    simp [G, pairGame, pairDeviation]
  have hfol : G.follow (power Q n) τ i = cexp Γ (fun θ s t ↦ pairPay α d (.inl (s i)) θ) := by
    unfold Game.follow payoff cexp
    refine sum_congr rfl fun θ _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hΓ θ t]
    refine sum_congr rfl fun s _ ↦ ?_
    simp [G, pairGame]
  have hpt : ∀ θ (s t : Profile (fun _ : I ↦ Fin n → Bool)),
      (if d * n ≤ (hammingDist (s i) (t i) : ℝ) then (1 : ℝ) else 0) -
        (if accuracy (s i) θ ≤ α - epsStar α d then 1 else 0) -
        (if accuracy (t i) θ ≤ α - epsStar α d then 1 else 0) ≤
      pairPay α d (.inr (s i, t i)) θ := by
    intro θ s t
    have hp := pairPay_mem α d (.inr (s i, t i)) θ
    have hA0 := (ind_mem (accuracy (s i) θ ≤ α - epsStar α d)).1
    have hB0 := (ind_mem (accuracy (t i) θ ≤ α - epsStar α d)).1
    by_cases hF : d * n ≤ (hammingDist (s i) (t i) : ℝ)
    · by_cases hA : accuracy (s i) θ ≤ α - epsStar α d
      · simp only [hF, hA, ↓reduceIte]; linarith [hp.1]
      · by_cases hB : accuracy (t i) θ ≤ α - epsStar α d
        · simp only [hF, hA, hB, ↓reduceIte]; linarith [hp.1]
        · have : pairPay α d (.inr (s i, t i)) θ = 1 := by
            simp only [pairPay]
            rw [ite_eq_left_iff]
            intro h
            exact absurd ⟨hF, (not_le.mp hA).le, (not_le.mp hB).le⟩ h
          simp only [hF, hA, hB, ↓reduceIte, this]; norm_num
    · simp only [hF, ↓reduceIte]; linarith [hp.1]
  have hdevge := cexp_mono Γ (fun θ s t ↦ hpt θ s t)
  rw [cexp_sub, cexp_sub, ← hdev] at hdevge
  have hA : cexp Γ (fun θ s _ ↦ if accuracy (s i) θ ≤ α - epsStar α d then (1 : ℝ) else 0) ≤ b := by
    rw [cexp_left]; exact power_accuracy_tail hP hn i hε
  have hB : cexp Γ (fun θ _ t ↦ if accuracy (t i) θ ≤ α - epsStar α d then (1 : ℝ) else 0) ≤ b := by
    rw [cexp_right]; exact power_accuracy_tail hQ hn i hε
  have hfolle : G.follow (power Q n) τ i ≤ 2 * b := by
    rw [hfol]
    have hb0 := (bn_pos α d n).le
    have hb1 := bn_le_one α d n
    have hc := cexp_const_mul Γ (2 * b) (fun _ _ _ ↦ 1)
    simp only [mul_one] at hc
    rw [cexp_one, mul_one] at hc
    rw [← hc]
    refine cexp_mono Γ fun θ s t ↦ ?_
    simp only [pairPay]
    have ha := accuracy_mem (s i) θ
    have : (1 - b) * accuracy (s i) θ ≤ 1 := by nlinarith [ha.1, ha.2]
    nlinarith
  have hgain := Regret.gain_le_maximum G (fun i t ↦ t i) (power Q n) τ i pairDeviation
  change _ ≤ cexp Γ (fun θ s t ↦ if d * n ≤ (hammingDist (s i) (t i) : ℝ) then (1 : ℝ) else 0)
    at hi
  linarith

/-- **Proposition 5.1, regret lower bound with the paper's constant**
`L - 2|𝓗| e^{-n∆²/8} - (2m + 2) e^{-2nϵ⋆²}`. -/
theorem pair_regret_ge_paper [Nonempty I] {α : ℝ} (hP : IsBinary P α) (hQ : IsBinary Q α)
    (h1 : 1 / 2 < α) {n : ℕ} (hn : 0 < n)
    (τ : (Fin n → Bool) → Profile (fun _ : I ↦ Fin n → Bool) → Law (I → PairAct n))
    (hτ : Comparison.sameOutcome (power P n) (power Q n) (truthRule (I := I) n) τ) :
    limitValue P Q - 2 * (minimalBad P Q).card * Real.exp (-(n * Delta P Q ^ 2 / 8)) -
        (2 * Fintype.card I + 2) * Real.exp (-2 * n * epsStar α (dist P Q) ^ 2) ≤
      Regret.maximum (pairGame I α (dist P Q) n) (fun i t ↦ t i) (power Q n) τ := by
  have h := pair_regret_ge hP hQ h1 hn τ hτ
  have hm : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hb := (bn_pos α (dist P Q) n).le
  unfold bn at h hb
  nlinarith

/-- The minimal regret of the truthful outcome of the pair-forecast game `G_n`. -/
def pairMinRegret [Nonempty I] (P Q : Information Bool (Profile (fun _ : I ↦ Bool))) (α : ℝ) (n : ℕ) : ℝ :=
  Regret.fixedMinimum (pairGame I α (dist P Q) n) (fun i t ↦ t i) (power Q n)
    (Regret.outcome (power P n) (truthRule (I := I) n))

/-- **Proposition 5.1, two-sided bounds on the minimal regret.** For `n ≥ 1`,
`L - 2|𝓗| e^{-n∆²/8} - 4 b_n ≤ minimal regret ≤ R_n ≤ L`. The gluing half of Lemma 4.2 is
the hypothesis `hglue` (it only serves to make `d > 0`, needed for obedience). -/
theorem pairMinRegret_bounds [Nonempty I] {α : ℝ} (hP : IsBinary P α) (hQ : IsBinary Q α)
    (h1 : 1 / 2 < α) (h2 : α < 1) (hglue : ∀ E, LawsAgree P Q E → Compatible P Q E)
    (hH : (minimalBad P Q).Nonempty) {n : ℕ} (hn : 0 < n) :
    limitValue P Q - 2 * (minimalBad P Q).card * Real.exp (-(n * Delta P Q ^ 2 / 8)) -
        4 * bn α (dist P Q) n ≤ pairMinRegret P Q α n ∧
      pairMinRegret P Q α n ≤ marketCost P Q n ∧ marketCost P Q n ≤ limitValue P Q := by
  have hprior := prior_eq_of_binary hP hQ
  unfold pairMinRegret
  refine ⟨le_fixedMinimum hprior _ _ fun τ hτ ↦ pair_regret_ge hP hQ h1 hn τ hτ,
    fixedMinimum_le_marketCost hprior _ _ (pair_obedient hP h1 h2 hn (dist_pos hprior hglue hH)),
    ?_⟩
  refine (marketCost_le P Q hprior n).trans ?_
  have hL := limitValue_nonneg P Q
  have : 0 ≤ 1 / (maxCard (fun _ : I ↦ Bool) : ℝ) ^ n := by positivity
  nlinarith

/-- **Proposition 5.1, limit.** The minimal regret in `G_n` converges to `L`. -/
theorem tendsto_pairMinRegret [Nonempty I] {α : ℝ} (hP : IsBinary P α) (hQ : IsBinary Q α)
    (h1 : 1 / 2 < α) (h2 : α < 1) (hglue : ∀ E, LawsAgree P Q E → Compatible P Q E)
    (hH : (minimalBad P Q).Nonempty) :
    Tendsto (pairMinRegret P Q α) atTop (𝓝 (limitValue P Q)) := by
  have hprior := prior_eq_of_binary hP hQ
  have hΔ := Delta_pos P Q hglue hH
  have hd := dist_pos hprior hglue hH
  have hε : 0 < epsStar α (dist P Q) := by
    unfold epsStar; have : 0 < 2 * α - 1 := by linarith
    positivity
  have e1 := tendsto_exp_neg (Delta P Q ^ 2 / 8) (by positivity)
  have e2 := tendsto_exp_neg (2 * epsStar α (dist P Q) ^ 2) (by positivity)
  have hlim : Tendsto (fun n : ℕ ↦ limitValue P Q -
      2 * (minimalBad P Q).card * Real.exp (-(n * Delta P Q ^ 2 / 8)) - 4 * bn α (dist P Q) n)
      atTop (𝓝 (limitValue P Q)) := by
    have h := ((tendsto_const_nhds (x := limitValue P Q)).sub
      (e1.const_mul ((2 : ℝ) * (minimalBad P Q).card))).sub (e2.const_mul 4)
    simp only [mul_zero, sub_zero] at h
    refine h.congr fun n ↦ ?_
    unfold bn
    congr 3
    · ring_nf
    · ring_nf
  exact tendsto_squeeze hlim (fun n hn ↦ (pairMinRegret_bounds hP hQ h1 h2 hglue hH hn).1)
    (fun n hn ↦ (pairMinRegret_bounds hP hQ h1 h2 hglue hH hn).2.1.trans
          (pairMinRegret_bounds hP hQ h1 h2 hglue hH hn).2.2)

end PairRegret

end Sec5
end PrivateForecast
