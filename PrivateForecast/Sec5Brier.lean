module

public import PrivateForecast.Sec5Pair

/-!
# The universal Brier contract, part (ii) (Proposition 5.2(ii))
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

namespace Brier

instance : Fintype Grid := ⟨{.low, .mid, .high}, by intro x; cases x <;> simp⟩

instance : Nonempty Grid := ⟨.mid⟩

theorem posterior_injective {n : ℕ} : Function.Injective (posterior (n := n)) := by
  intro r r' h
  funext k
  have := congrFun h k
  unfold posterior at this
  cases hr : r k <;> cases hr' : r' k <;> simp_all

/-- Payments lie in `[0,1]` for every `n` (for `n = 0`, `1/n = 0` in Lean). -/
theorem payment_mem {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) (q : Fin n → Grid)
    (θ : Fin n → Bool) : payment α q θ ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [payment, Nat.cast_zero, div_zero, zero_mul, sub_zero, one_mul, zero_add]
    exact Sec5.ind_mem _
  · exact ⟨payment_nonneg hα0 hα1 hn q θ, payment_le_one hα0 hα1 hn q θ⟩

end Brier

namespace Sec5
open Brier

/-- The `n`-market universal Brier game `Ĝ_n`: each player reports `q ∈ {1-α, 1/2, α}ⁿ` and is
paid `U_n(q, θ)`. No payoff externalities by construction. -/
def brierGame (I : Type) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    Game I (Fin n → Bool) (fun _ ↦ Fin n → Grid) where
  utility i θ a := payment α (a i) θ
  bounded i θ a := payment_mem hα0 hα1 n (a i) θ

section BrierGame
variable {I : Type} [Fintype I] [DecidableEq I]
  {P Q : Information Bool (Profile (fun _ : I ↦ Bool))}

/-- The truthful outcome of `Ĝ_n`: every player reports its posterior vector `p(s_i)`. -/
def brierTruth (n : ℕ) :
    (Fin n → Bool) → Profile (fun _ : I ↦ Fin n → Bool) → Law (I → Fin n → Grid) :=
  pointRule (fun s j ↦ posterior (s j))

/-- Truthful reporting is obedient in `Ĝ_n` under `μ^{⊗n}` (from Proposition 5.2(i)). -/
theorem brier_obedient {α : ℝ} (hP : IsBinary P α) (h1 : 1 / 2 < α) (h2 : α < 1)
    {n : ℕ} (hn : 0 < n) :
    (brierGame I (α := α) (by linarith) h2.le n).Obedient (fun i s ↦ s i) (power P n)
      (brierTruth (I := I) n) := by
  unfold Game.Obedient
  intro i r e
  beta_reduce
  calc _ = ∑ x : (Fin n → Bool) × Profile (fun _ : I ↦ Fin n → Bool),
        (if x.2 i = r then (power P n).weight x.1 x.2 else 0) *
          payment α (e (posterior r)) x.1 :=
        Finset.sum_congr rfl fun x _ ↦ by
          by_cases h : x.2 i = r <;> simp [h, brierTruth, pointRule, expected_point, brierGame]
    _ ≤ ∑ x : (Fin n → Bool) × Profile (fun _ : I ↦ Fin n → Bool),
        (if x.2 i = r then (power P n).weight x.1 x.2 else 0) * payment α (posterior r) x.1 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, source_cond hP n i r,
          source_cond hP n i r]
        exact mul_le_mul_of_nonneg_left (truthful_optimal h1 h2 hn r _) (by positivity)
    _ = _ := Finset.sum_congr rfl fun x _ ↦ by
          by_cases h : x.2 i = r <;> simp [h, brierTruth, pointRule, expected_point, brierGame]

/-- The averaging deviation: keep coordinates where the recommendation agrees with the
posterior of the own target forecast and report `1/2` elsewhere (`q̄ = (p(r) + p(t)) / 2`). -/
def avgDeviation {n : ℕ} (t : Fin n → Bool) (q : Fin n → Grid) : Fin n → Grid :=
  fun k ↦ if q k = posterior t k then q k else .mid

/-- `ℓ(q̄, θ) = ½ ℓ(p(r), θ) + ½ ℓ(p(t), θ) - κ d_H(r, t) / n`. -/
theorem loss_avg (α : ℝ) {n : ℕ} (r t θ : Fin n → Bool) :
    loss α (avgDeviation t (posterior r)) θ =
      loss α (posterior r) θ / 2 + loss α (posterior t) θ / 2 -
        kappa α * hammingDist r t / n := by
  unfold loss
  have hk : ∀ k, ((avgDeviation t (posterior r) k).val α - bval (θ k)) ^ 2 =
      ((posterior r k).val α - bval (θ k)) ^ 2 / 2 + ((posterior t k).val α - bval (θ k)) ^ 2 / 2
        - kappa α * (if r k ≠ t k then 1 else 0) := by
    intro k
    unfold avgDeviation posterior kappa
    cases r k <;> cases t k <;> cases θ k <;> simp [Grid.val, bval] <;> ring
  simp_rw [hk]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    ← Finset.sum_div]
  have hd : ∑ k, (if r k ≠ t k then (1 : ℝ) else 0) = hammingDist r t := by
    rw [hammingDist, Finset.natCast_card_filter]
  rw [hd]
  ring

end BrierGame

/-! ### Proposition 5.2(ii): regret of exact reproductions -/

section BrierRegret
variable {I : Type} [Fintype I] [DecidableEq I]
  {P Q : Information Bool (Profile (fun _ : I ↦ Bool))}

theorem sum_fiber {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (π : X → Y)
    (g : X → ℝ) (h : Y → ℝ) :
    ∑ x, g x * h (π x) = ∑ y, (∑ x, if π x = y then g x else 0) * h y := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- The market statistic `(p(s_i) - θ)²`. -/
def sqLoss (α : ℝ) (i : I) (p : Bool × Profile (fun _ : I ↦ Bool)) : ℝ :=
  ((if p.2 i then Grid.high else Grid.low).val α - bval p.1) ^ 2

omit [Fintype I] [DecidableEq I] in
theorem sqLoss_mem {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i : I)
    (p : Bool × Profile (fun _ : I ↦ Bool)) : sqLoss α i p ∈ Set.Icc (0 : ℝ) 1 :=
  term_mem hα0 hα1 _ _

omit [Fintype I] [DecidableEq I] in
theorem loss_posterior_eq (α : ℝ) {n : ℕ} (i : I) (θ : Fin n → Bool)
    (s : Profile (fun _ : I ↦ Fin n → Bool)) :
    loss α (posterior (s i)) θ = (1 / n : ℝ) * ∑ k, sqLoss α i (θ k, market s k) := rfl

theorem mean_sqLoss {α : ℝ} (hP : IsBinary P α) (i : I) : mean P (sqLoss α i) = lstar α := by
  unfold mean
  have : ∀ ω, ∑ x, P.weight ω x * sqLoss α i (ω, x) =
      ∑ b, ((if b = ω then α else 1 - α) / 2) *
        ((if b then Grid.high else Grid.low).val α - bval ω) ^ 2 := by
    intro ω
    simp only [sqLoss]
    rw [sum_fiber (fun x : Profile (fun _ : I ↦ Bool) ↦ x i) (P.weight ω)
      (fun b ↦ ((if b then Grid.high else Grid.low).val α - bval ω) ^ 2)]
    exact sum_congr rfl fun b _ ↦ by rw [hP i ω b]
  simp_rw [this]
  simp only [Fintype.sum_bool]
  simp [Grid.val, bval, lstar]
  ring

/-- **Proposition 5.2(ii), regret lower bound.** Let `d = ∆ / (2 max |E|)` and suppose
`ζ_n ≤ κ d / 2`. Every exact reproduction `τ` under `ν^{⊗n}` of the truthful outcome of the
universal Brier game has regret at least
`(1 - 1/n) (L - 2|𝓗| e^{-n∆²/8} - 2 e^{-nκ²d²/2}) - (1/n + κ/n²)`. -/
theorem brier_regret_ge [Nonempty I] {α : ℝ} (hP : IsBinary P α) (hQ : IsBinary Q α)
    (h1 : 1 / 2 < α) (h2 : α < 1) {n : ℕ} (hn : 0 < n)
    (hζ : zeta α n ≤ kappa α * dist P Q / 2)
    (τ : (Fin n → Bool) → Profile (fun _ : I ↦ Fin n → Bool) → Law (I → Fin n → Grid))
    (hτ : Comparison.sameOutcome (power P n) (power Q n) (brierTruth (I := I) n) τ) :
    (1 - 1 / n) * (limitValue P Q -
        2 * (minimalBad P Q).card * Real.exp (-(n * Delta P Q ^ 2 / 8)) -
        2 * Real.exp (-(n * kappa α ^ 2 * dist P Q ^ 2 / 2))) - (1 / n + kappa α / n ^ 2) ≤
      Regret.maximum (brierGame I (α := α) (by linarith) h2.le n) (fun i t ↦ t i)
        (power Q n) τ := by
  have hα0 : 0 ≤ α := by linarith
  have hα1 : α ≤ 1 := h2.le
  set d := dist P Q with hd
  set G := brierGame I (α := α) (by linarith) h2.le n with hG
  set κ := kappa α with hκ
  have hκ0 : 0 < κ := kappa_pos h1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact hn'
    linarith
  have hprior := prior_eq_of_binary hP hQ
  have hinj : Function.Injective (fun (s : Profile (fun _ : I ↦ Fin n → Bool)) (j : I) ↦
      posterior (s j)) :=
    fun s s' h ↦ funext fun j ↦ posterior_injective (congrFun h j)
  obtain ⟨Γ, hΓ⟩ := reproduction_coupling (power P n) (power Q n) _ hinj τ hτ
  obtain ⟨i, hi⟩ := exists_far_player P Q hprior hn Γ
  have hd0 : 0 ≤ d := dist_nonneg P Q
  have hdev : G.deviate (fun i t ↦ t i) (power Q n) τ i avgDeviation =
      cexp Γ (fun θ s t ↦ payment α (avgDeviation (t i) (posterior (s i))) θ) := by
    unfold Game.deviate payoff cexp
    refine sum_congr rfl fun θ _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hΓ θ t]
    refine sum_congr rfl fun s _ ↦ ?_
    simp [G, brierGame]
  have hfol : G.follow (power Q n) τ i = cexp Γ (fun θ s t ↦ payment α (posterior (s i)) θ) := by
    unfold Game.follow payoff cexp
    refine sum_congr rfl fun θ _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hΓ θ t]
    refine sum_congr rfl fun s _ ↦ ?_
    simp [G, brierGame]
  -- pointwise bound for the deviation
  have hpt : ∀ θ (s t : Profile (fun _ : I ↦ Fin n → Bool)),
      (1 - 1 / (n : ℝ)) * ((if d * n ≤ (hammingDist (s i) (t i) : ℝ) then (1 : ℝ) else 0) -
        (if lstar α + κ * d / 2 ≤ loss α (posterior (s i)) θ then 1 else 0) -
        (if lstar α + κ * d / 2 ≤ loss α (posterior (t i)) θ then 1 else 0)) ≤
      payment α (avgDeviation (t i) (posterior (s i))) θ := by
    intro θ s t
    have hp := payment_nonneg hα0 hα1 hn (avgDeviation (t i) (posterior (s i))) θ
    have hA0 := (ind_mem (lstar α + κ * d / 2 ≤ loss α (posterior (s i)) θ)).1
    have hB0 := (ind_mem (lstar α + κ * d / 2 ≤ loss α (posterior (t i)) θ)).1
    by_cases hF : d * n ≤ (hammingDist (s i) (t i) : ℝ)
    · by_cases hA : lstar α + κ * d / 2 ≤ loss α (posterior (s i)) θ
      · simp only [hF, hA, ↓reduceIte]; nlinarith
      · by_cases hB : lstar α + κ * d / 2 ≤ loss α (posterior (t i)) θ
        · simp only [hF, hA, hB, ↓reduceIte]; nlinarith
        · simp only [hF, hA, hB, ↓reduceIte, sub_zero, mul_one]
          have hl := loss_avg α (s i) (t i) θ
          have hdn : κ * d ≤ κ * hammingDist (s i) (t i) / n := by
            rw [le_div_iff₀ hn0]; nlinarith
          have hbonus : loss α (avgDeviation (t i) (posterior (s i))) θ ≤ lstar α - zeta α n := by
            rw [hl, ← hκ]; push Not at hA hB; linarith
          unfold payment
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hbonus h]
          have := loss_le_one hα0 hα1 (avgDeviation (t i) (posterior (s i))) θ
          have : 0 ≤ 1 / (n : ℝ) * (1 - loss α (avgDeviation (t i) (posterior (s i))) θ) :=
            mul_nonneg (by positivity) (by linarith)
          linarith
    · simp only [hF, ↓reduceIte]; nlinarith
  have hdevge := cexp_mono Γ (fun θ s t ↦ hpt θ s t)
  rw [cexp_const_mul, cexp_sub, cexp_sub, ← hdev] at hdevge
  have hξ : 0 ≤ κ * d / 2 := by positivity
  have he2 : Real.exp (-2 * n * (κ * d / 2) ^ 2) = Real.exp (-(n * κ ^ 2 * d ^ 2 / 2)) := by
    congr 1; ring
  have hA : cexp Γ (fun θ s _ ↦ if lstar α + κ * d / 2 ≤ loss α (posterior (s i)) θ
      then (1 : ℝ) else 0) ≤ Real.exp (-(n * κ ^ 2 * d ^ 2 / 2)) := by
    rw [cexp_left, ← he2]
    have h := power_tail_upper P hn (sqLoss α i) (sqLoss_mem hα0 hα1 i) hξ
    rw [mean_sqLoss hP i] at h
    exact h
  have hB : cexp Γ (fun θ _ t ↦ if lstar α + κ * d / 2 ≤ loss α (posterior (t i)) θ
      then (1 : ℝ) else 0) ≤ Real.exp (-(n * κ ^ 2 * d ^ 2 / 2)) := by
    rw [cexp_right, ← he2]
    have h := power_tail_upper Q hn (sqLoss α i) (sqLoss_mem hα0 hα1 i) hξ
    rw [mean_sqLoss hQ i] at h
    exact h
  -- following earns at most `1/n + κ/n²`
  have hfolle : G.follow (power Q n) τ i ≤ 1 / n + κ / n ^ 2 := by
    rw [hfol]
    have hpt2 : ∀ θ (s t : Profile (fun _ : I ↦ Fin n → Bool)),
        payment α (posterior (s i)) θ ≤ 1 / n * 1 + (1 - 1 / (n : ℝ)) *
          (if loss α (posterior (s i)) θ ≤ lstar α - zeta α n then 1 else 0) := by
      intro θ s t
      unfold payment
      have := loss_nonneg hα0 hα1 (posterior (s i)) θ
      have : 1 / (n : ℝ) * (1 - loss α (posterior (s i)) θ) ≤ 1 / n * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hm := cexp_mono Γ (fun θ s t ↦ hpt2 θ s t)
    rw [cexp_add, cexp_const_mul, cexp_const_mul, cexp_one,
      cexp_left Γ (fun θ s ↦ if loss α (posterior (s i)) θ ≤ lstar α - zeta α n
        then (1 : ℝ) else 0)] at hm
    have htail := power_tail_lower P hn (sqLoss α i) (sqLoss_mem hα0 hα1 i)
      (Real.sqrt_nonneg (Real.log ((n : ℝ) ^ 2 / kappa α) / (2 * n)))
    rw [mean_sqLoss hP i] at htail
    have hz : Real.exp (-2 * n * Real.sqrt (Real.log ((n : ℝ) ^ 2 / kappa α) / (2 * n)) ^ 2) =
        κ / n ^ 2 := exp_zeta h1 h2 hn
    rw [hz] at htail
    have htail' : ∑ θ, ∑ s, (power P n).weight θ s *
        (if loss α (posterior (s i)) θ ≤ lstar α - zeta α n then (1 : ℝ) else 0) ≤ κ / n ^ 2 :=
      htail
    have : (1 - 1 / (n : ℝ)) * ∑ θ, ∑ s, (power P n).weight θ s *
        (if loss α (posterior (s i)) θ ≤ lstar α - zeta α n then (1 : ℝ) else 0) ≤
        1 * (κ / n ^ 2) := by
      refine mul_le_mul (by have : 0 ≤ 1 / (n : ℝ) := by positivity
                            linarith) htail' ?_ (by norm_num)
      exact sum_nonneg fun θ _ ↦ sum_nonneg fun s _ ↦
        mul_nonneg ((power P n).nonneg _ _) (ind_mem _).1
    linarith
  have hgain := Regret.gain_le_maximum G (fun i t ↦ t i) (power Q n) τ i avgDeviation
  change _ ≤ cexp Γ (fun θ s t ↦ if d * n ≤ (hammingDist (s i) (t i) : ℝ) then (1 : ℝ) else 0)
    at hi
  have hfin : (1 - 1 / (n : ℝ)) * (limitValue P Q -
      2 * (minimalBad P Q).card * Real.exp (-(n * Delta P Q ^ 2 / 8)) -
      2 * Real.exp (-(n * κ ^ 2 * d ^ 2 / 2))) ≤
      (1 - 1 / (n : ℝ)) * (cexp Γ (fun θ s t ↦ if d * n ≤ (hammingDist (s i) (t i) : ℝ)
        then (1 : ℝ) else 0) -
        cexp Γ (fun θ s _ ↦ if lstar α + κ * d / 2 ≤ loss α (posterior (s i)) θ
          then (1 : ℝ) else 0) -
        cexp Γ (fun θ _ t ↦ if lstar α + κ * d / 2 ≤ loss α (posterior (t i)) θ
          then (1 : ℝ) else 0)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0
  linarith

end BrierRegret

/-! ### Proposition 5.2(ii): the minimal regret converges to `L` -/

section BrierLimit
variable {I : Type} [Fintype I] [DecidableEq I]
  {P Q : Information Bool (Profile (fun _ : I ↦ Bool))}

/-- `ζ_n → 0`. -/
theorem tendsto_zeta {α : ℝ} (h1 : 1 / 2 < α) :
    Tendsto (zeta α) atTop (𝓝 0) := by
  have hk := kappa_pos h1
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    refine this.congr fun n ↦ ?_
    simp
  have hc : Tendsto (fun n : ℕ ↦ (Real.log (kappa α) / 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hg : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) ^ 2 / kappa α) / (2 * n)) atTop (𝓝 0) := by
    have h := hlog.sub hc
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.log_div (by positivity) hk.ne', Real.log_pow]
    field_simp
    ring
  have := (Real.continuous_sqrt.tendsto 0).comp hg
  rw [Real.sqrt_zero] at this
  exact this

/-- The minimal regret of the truthful outcome of the universal Brier game `Ĝ_n`. -/
def brierMinRegret [Nonempty I] (P Q : Information Bool (Profile (fun _ : I ↦ Bool))) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) : ℝ :=
  Regret.fixedMinimum (brierGame I hα0 hα1 n) (fun i t ↦ t i) (power Q n)
    (Regret.outcome (power P n) (brierTruth (I := I) n))

/-- **Proposition 5.2(ii), two-sided bounds on the minimal regret.** For `n ≥ 1` with
`ζ_n ≤ κ d / 2`:
`(1 - 1/n)(L - 2|𝓗| e^{-n∆²/8} - 2e^{-nκ²d²/2}) - 1/n - κ/n² ≤ minimal regret ≤ R_n ≤ L`. -/
theorem brierMinRegret_bounds [Nonempty I] {α : ℝ} (hP : IsBinary P α) (hQ : IsBinary Q α)
    (h1 : 1 / 2 < α) (h2 : α < 1) {n : ℕ} (hn : 0 < n)
    (hζ : zeta α n ≤ kappa α * dist P Q / 2) :
    (1 - 1 / n) * (limitValue P Q -
        2 * (minimalBad P Q).card * Real.exp (-(n * Delta P Q ^ 2 / 8)) -
        2 * Real.exp (-(n * kappa α ^ 2 * dist P Q ^ 2 / 2))) - (1 / n + kappa α / n ^ 2) ≤
        brierMinRegret P Q (by linarith) h2.le n ∧
      brierMinRegret P Q (by linarith) h2.le n ≤ marketCost P Q n ∧
      marketCost P Q n ≤ limitValue P Q := by
  have hprior := prior_eq_of_binary hP hQ
  unfold brierMinRegret
  refine ⟨le_fixedMinimum hprior _ _ fun τ hτ ↦ brier_regret_ge hP hQ h1 h2 hn hζ τ hτ,
    fixedMinimum_le_marketCost hprior _ _ (brier_obedient hP h1 h2 hn), ?_⟩
  refine (marketCost_le P Q hprior n).trans ?_
  have hL := limitValue_nonneg P Q
  have : 0 ≤ 1 / (maxCard (fun _ : I ↦ Bool) : ℝ) ^ n := by positivity
  nlinarith

/-- **Proposition 5.2(ii), limit.** For binary structures with the same accuracy (and the
gluing half of Lemma 4.2 as the hypothesis `hglue`), the minimal regret of the truthful
outcome of the universal Brier game converges to `L`. -/
theorem tendsto_brierMinRegret [Nonempty I] {α : ℝ} (hP : IsBinary P α) (hQ : IsBinary Q α)
    (h1 : 1 / 2 < α) (h2 : α < 1) (hglue : ∀ E, LawsAgree P Q E → Compatible P Q E)
    (hH : (minimalBad P Q).Nonempty) :
    Tendsto (brierMinRegret P Q (α := α) (by linarith) h2.le) atTop (𝓝 (limitValue P Q)) := by
  have hprior := prior_eq_of_binary hP hQ
  have hΔ := Delta_pos P Q hglue hH
  have hd := dist_pos hprior hglue hH
  have hk := kappa_pos h1
  have e1 := tendsto_exp_neg (Delta P Q ^ 2 / 8) (by positivity)
  have e2 := tendsto_exp_neg (kappa α ^ 2 * dist P Q ^ 2 / 2) (by positivity)
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv2 : Tendsto (fun n : ℕ ↦ kappa α / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have := (hinv.pow 2).const_mul (kappa α)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    refine this.congr fun n ↦ ?_
    ring
  have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) * (limitValue P Q -
      2 * (minimalBad P Q).card * Real.exp (-(n * Delta P Q ^ 2 / 8)) -
      2 * Real.exp (-(n * kappa α ^ 2 * dist P Q ^ 2 / 2))) - (1 / n + kappa α / n ^ 2))
      atTop (𝓝 (limitValue P Q)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
      (((tendsto_const_nhds (x := limitValue P Q)).sub
        (e1.const_mul ((2 : ℝ) * (minimalBad P Q).card))).sub (e2.const_mul 2))
      |>.sub (hinv.add hinv2)
    simp only [sub_zero, mul_zero, one_mul, add_zero] at h
    refine h.congr fun n ↦ ?_
    congr 4
    · ring_nf
    · ring_nf
  have hζ : ∀ᶠ n in atTop, zeta α n ≤ kappa α * dist P Q / 2 :=
    ((tendsto_zeta h1).eventually (gt_mem_nhds (by positivity))).mono fun n h ↦ h.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, hζ] with n hn hz
    exact (brierMinRegret_bounds hP hQ h1 h2 hn hz).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hprior := prior_eq_of_binary hP hQ
    refine (fixedMinimum_le_marketCost hprior _ _ (brier_obedient hP h1 h2 hn)).trans ?_
    refine (marketCost_le P Q hprior n).trans ?_
    have hL := limitValue_nonneg P Q
    have : 0 ≤ 1 / (maxCard (fun _ : I ↦ Bool) : ℝ) ^ n := by positivity
    nlinarith

end BrierLimit

end Sec5
end PrivateForecast
