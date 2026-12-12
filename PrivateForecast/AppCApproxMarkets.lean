module

public import PrivateForecast.AppCApprox
public import PrivateForecast.Limit
public import PrivateForecast.LeadingLimit

/-!
# Approximate reproduction across independent markets

`R_{n,ε} = approxCost (power P n) (power Q n) ε`, where the tolerance `ε` applies to the joint
state–action law of the whole block.

* `approx_markets_bounds`: for some `c, C > 0` and all `n ≥ 1`, `0 ≤ ε ≤ 1`,
  `max 0 (L - 2ε - C e^{-cn}) ≤ R_{n,ε} ≤ (1 - ε) R_n ≤ (1 - ε) L (1 - K^{-n})`.
* `tendsto_approx_markets`: `R_{n,ε_n} → L` whenever `ε_n → 0`.
* `leading_approx_one_percent`: in the leading example, at the fixed tolerance `1/100`,
  `R_{n,1/100} ≤ 99/200` for every `n` and, for every `δ > 0`, eventually
  `R_{n,1/100} ≥ 12/25 - δ`.

No convergence statement is made at a fixed positive tolerance: the bounds leave a gap
between `L - 2ε` and `(1 - ε) L`.
-/

@[expose] public section

open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
namespace Approx
open QIS

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω] [DecidableEq Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]

/-- `R_{n,ε}`: the approximate cost of the block of `n` independent markets. -/
abbrev approxMarketCost (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (n : ℕ)
    (ε : ℝ) : ℝ :=
  approxCost (power P n) (power Q n) ε

/-- **Approximate reproduction across markets (Corollary 9.3).** -/
theorem approx_markets_bounds (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      max 0 (limitValue P Q - 2 * ε - C * Real.exp (-c * n)) ≤ approxMarketCost P Q n ε ∧
      approxMarketCost P Q n ε ≤ (1 - ε) * marketCost P Q n ∧
      (1 - ε) * marketCost P Q n ≤
        (1 - ε) * (limitValue P Q * (1 - 1 / (maxCard T : ℝ) ^ n)) := by
  obtain ⟨c, hc, C, hC, h⟩ := independent_market_bounds P Q hprior
  refine ⟨c, hc, C, hC, fun n hn ε h0 h1 ↦ ?_⟩
  have hb := approxCost_bounds (power P n) (power Q n) (power_prior_eq hprior n) h0 h1
  obtain ⟨hlo, hup⟩ := h n hn
  refine ⟨le_trans ?_ hb.1, hb.2, mul_le_mul_of_nonneg_left hup (by linarith)⟩
  exact max_le_max le_rfl (by unfold marketCost at hlo; linarith)

/-- `R_{n,ε_n} → L` whenever `ε_n → 0`. -/
theorem tendsto_approx_markets (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) (ε : ℕ → ℝ) (h0 : ∀ n, 0 ≤ ε n) (h1 : ∀ n, ε n ≤ 1)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ approxMarketCost P Q n (ε n)) atTop (𝓝 (limitValue P Q)) := by
  obtain ⟨c, hc, C, hC, h⟩ := approx_markets_bounds P Q hprior
  have hL := limitValue_nonneg P Q
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-c * n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
    exact Real.tendsto_exp_atBot.comp this
  have hlow : Tendsto (fun n : ℕ ↦ limitValue P Q - 2 * ε n - C * Real.exp (-c * n)) atTop
      (𝓝 (limitValue P Q)) := by
    simpa using ((tendsto_const_nhds (x := limitValue P Q)).sub (hε.const_mul 2)).sub
      (hexp.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn using
      (le_max_right _ _).trans (h n hn (ε n) (h0 n) (h1 n)).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨-, h2, h3⟩ := h n hn (ε n) (h0 n) (h1 n)
    have : 0 ≤ 1 / (maxCard T : ℝ) ^ n := by positivity
    have : (1 - ε n) * (limitValue P Q * (1 - 1 / (maxCard T : ℝ) ^ n)) ≤ limitValue P Q := by
      have := h0 n
      have := h1 n
      have : limitValue P Q * (1 - 1 / (maxCard T : ℝ) ^ n) ≤ limitValue P Q := by nlinarith
      have : 0 ≤ limitValue P Q * (1 - 1 / (maxCard T : ℝ) ^ n) := by
        have : 1 / (maxCard T : ℝ) ^ n ≤ 1 := by
          have hK : (1 : ℝ) ≤ maxCard T := by
            have : 1 ≤ maxCard T := by
              obtain ⟨i⟩ := (inferInstance : Nonempty I)
              exact (Fintype.card_pos (α := T i)).trans_le
                (Finset.le_sup (f := fun i ↦ Fintype.card (T i)) (mem_univ i))
            exact_mod_cast this
          rw [div_le_one (by positivity)]
          exact one_le_pow₀ hK
        nlinarith
      nlinarith
    linarith

/-- The vendor example at the fixed block tolerance `1/100`: `R_{n,1/100} ≤ 99/200` for all
`n ≥ 1`, and `R_{n,1/100} ≥ 12/25 - δ` for all large `n`. These bounds do not show that
`R_{n,1/100}` converges. -/
theorem leading_approx_one_percent :
    (∀ n : ℕ, 0 < n → approxMarketCost privateForecasts commonForecast n (1 / 100) ≤ 99 / 200) ∧
    ∀ δ > 0, ∀ᶠ n in atTop,
      12 / 25 - δ ≤ approxMarketCost privateForecasts commonForecast n (1 / 100) := by
  obtain ⟨c, hc, C, hC, h⟩ := approx_markets_bounds privateForecasts commonForecast same_prior
  rw [limitValue_leading] at h
  refine ⟨fun n hn ↦ ?_, fun δ hδ ↦ ?_⟩
  · obtain ⟨-, h2, h3⟩ := h n hn (1 / 100) (by norm_num) (by norm_num)
    have : 0 ≤ 1 / (maxCard (fun _ : Fin 2 ↦ Bool) : ℝ) ^ n := by positivity
    nlinarith
  · have hexp : Tendsto (fun n : ℕ ↦ C * Real.exp (-c * n)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul C
    filter_upwards [eventually_gt_atTop 0, hexp.eventually (gt_mem_nhds hδ)] with n hn he
    have := (le_max_right _ _).trans (h n hn (1 / 100) (by norm_num) (by norm_num)).1
    linarith

end Approx
end PrivateForecast
end
