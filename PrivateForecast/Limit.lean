module

public import PrivateForecast.LowerBound
public import PrivateForecast.UpperBound

/-!
# Theorem 3.2: the independent-market limit

`L - C e^{-cn} ≤ R_n ≤ L (1 - K^{-n})` for all `n ≥ 1`, and therefore `R_n → L`, where
`L = 1 - β(𝒞)` and `𝒞` is the family of compatible groups.
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

section Limit
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)]

/-- **Theorem 3.2, lower bound, statistical form.** -/
theorem eta_power_ge [Nonempty I] [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      limitValue P Q - C * Real.exp (-c * n) ≤ eta (power P n) (power Q n) := by
  classical
  obtain ⟨ξ, hξ, hthr⟩ := exists_threshold P Q hprior
  refine ⟨ξ ^ 2 / 2, by positivity, 2 * cellCount Ω S T + 1, by positivity, fun n hn ↦ ?_⟩
  have hpr := power_prior_eq hprior n
  have hne := Comparison.free_nonempty (power P n) (power Q n)
    (fun i (s : Profile (fun i ↦ Fin n → S i)) ↦ s i)
    (fun i (t : Profile (fun i ↦ Fin n → T i)) ↦ t i) (fun _ ↦ uniform)
    (independentCoupling (power P n) (power Q n) hpr uniform)
  have he : 0 ≤ Real.exp (-(ξ ^ 2 / 2) * n) := (Real.exp_pos _).le
  unfold eta Comparison.eta
  refine le_csInf hne ?_
  rintro b ⟨-, C, g, hg⟩
  obtain ⟨i, hi⟩ := exists_large_error P Q hξ hthr hprior hn C g
  have := hi.trans (hg i)
  nlinarith

/-- **Theorem 3.2, lower bound.** `R_n ≥ L - C e^{-cn}`. -/
theorem marketCost_ge [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      limitValue P Q - C * Real.exp (-c * n) ≤ marketCost P Q n := by
  obtain ⟨c, hc, C, hC, h⟩ := eta_power_ge P Q hprior
  refine ⟨c, hc, C, hC, fun n hn ↦ ?_⟩
  unfold marketCost cost
  rw [operational_eq_statistical _ _ (power_prior_eq hprior n)]
  exact h n hn

/-- **Theorem 3.2.** Exponential two-sided bounds for the operational cost. -/
theorem independent_market_bounds [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 0 < n →
      limitValue P Q - C * Real.exp (-c * n) ≤ marketCost P Q n ∧
        marketCost P Q n ≤ limitValue P Q * (1 - 1 / (maxCard T : ℝ) ^ n) := by
  obtain ⟨c, hc, C, hC, h⟩ := marketCost_ge P Q hprior
  exact ⟨c, hc, C, hC, fun n hn ↦ ⟨h n hn, marketCost_le P Q hprior n⟩⟩

theorem limitValue_nonneg [Nonempty I] (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) :
    0 ≤ limitValue P Q := by
  unfold limitValue; linarith [coverValue_le_one (𝒞 := Compatible P Q)]

/-- **Theorem 3.2, limit.** `R_n → L = 1 - β(𝒞)`. -/
theorem tendsto_marketCost [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior) :
    Tendsto (marketCost P Q) atTop (𝓝 (limitValue P Q)) := by
  obtain ⟨c, hc, C, hC, h⟩ := marketCost_ge P Q hprior
  have hL := limitValue_nonneg P Q
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-c * n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
    exact Real.tendsto_exp_atBot.comp this
  have hlow : Tendsto (fun n : ℕ ↦ limitValue P Q - C * Real.exp (-c * n)) atTop
      (𝓝 (limitValue P Q)) := by
    simpa using (tendsto_const_nhds (x := limitValue P Q)).sub (hexp.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn using h n hn
  · refine Eventually.of_forall fun n ↦ (marketCost_le P Q hprior n).trans ?_
    have : 0 ≤ 1 / (maxCard T : ℝ) ^ n := by positivity
    nlinarith

end Limit
end PrivateForecast
end
