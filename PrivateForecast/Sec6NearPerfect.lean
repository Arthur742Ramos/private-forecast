module

public import PrivateForecast.Sec6Tools

/-!
# Section 6.2: an exact transition near perfect forecasts (Proposition 6.3)

Example 3.5 with a general accuracy `α ∈ [0, 1]`:

* `privateForecastsα α`: two conditionally independent private forecasts of accuracy `α`;
* `commonForecastα α`: one common forecast of accuracy `α` observed by both firms.

Let `d = 2 α (1 - α)` be the probability that the two private forecasts disagree in a market.

* `marketCost_nearPerfect_le`: `R_n ≤ ½ (1 - (1 - d)^n)` for every `α` and `n`
  (common vector = one firm's whole vector chosen by a fair coin, identity kernels).
* `marketCost_leading_le`: the Table 1 upper bound `R_n ≤ ½ (1 - (5/8)^n)` for `α = 3/4`.
* `marketCost_nearPerfect_ge`: `R_n ≥ ½ (1 - (1 - d)^n) - 2 n (1 - α) / M - M d` for all
  `M > 0` (the lower bound in the proof of Proposition 6.3).
* `tendsto_nearPerfect`: **Proposition 6.3.** If `α_n = 1 - q_n` with `n q_n → λ` then
  `R_n → ½ (1 - e^{-2λ})`.
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

/-! ## Example 3.5 with accuracy `α` -/

/-- Probability that a forecast of accuracy `α` equals `b` in state `θ`. -/
def accα (α : ℝ) (θ b : Bool) : ℝ := if b = θ then α else 1 - α

theorem accα_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (θ b : Bool) : 0 ≤ accα α θ b := by
  unfold accα; split_ifs <;> linarith

/-- `μ`: two conditionally independent private forecasts of accuracy `α`. -/
def privateForecastsα (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : Information Bool Pair where
  weight θ s := 1/2 * (accα α θ (s 0) * accα α θ (s 1))
  nonneg θ s := by
    have := accα_nonneg h0 h1 θ (s 0); have := accα_nonneg h0 h1 θ (s 1); positivity
  total := by simp [sum_pair, accα]; ring

/-- `ν`: one common forecast of accuracy `α` observed by both firms. -/
def commonForecastα (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : Information Bool Pair where
  weight θ t := 1/2 * (if t 0 = t 1 then accα α θ (t 0) else 0)
  nonneg θ t := by
    have := accα_nonneg h0 h1 θ (t 0)
    split_ifs <;> positivity
  total := by simp [sum_pair, accα]; ring

theorem information_ext {Ω S : Type} [Fintype Ω] [Fintype S] {P Q : Information Ω S}
    (h : P.weight = Q.weight) : P = Q := by
  cases P; cases Q; cases h; rfl

theorem accα_three_quarters : accα (3/4) = acc := by
  funext θ b; unfold accα acc; norm_num

theorem privateForecastsα_three_quarters (h0 h1) :
    privateForecastsα (3/4) h0 h1 = privateForecasts := by
  apply information_ext
  funext θ s
  simp only [privateForecastsα, privateForecasts, accα_three_quarters]

theorem commonForecastα_three_quarters (h0 h1) :
    commonForecastα (3/4) h0 h1 = commonForecast := by
  apply information_ext
  funext θ s
  simp only [commonForecastα, commonForecast, accα_three_quarters]

section Fixed
variable {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)

theorem same_priorα : (privateForecastsα α h0 h1).prior = (commonForecastα α h0 h1).prior := by
  funext θ
  cases θ <;> simp [Information.prior, mass, sum_pair, privateForecastsα, commonForecastα,
    accα] <;> ring

/-! ### One-market computations -/

theorem one_ind (i : Fin 2) (b : Bool) :
    ∑ ω, ∑ s, (privateForecastsα α h0 h1).weight ω s * (if s i = b then 1 else 0) = 1/2 := by
  fin_cases i <;> cases b <;> simp [sum_pair, privateForecastsα, accα] <;> ring

theorem one_ind_disagree (i : Fin 2) (b : Bool) :
    ∑ ω, ∑ s, (privateForecastsα α h0 h1).weight ω s *
      ((if s i = b then 1 else 0) * (if s 0 = s 1 then 0 else 1)) =
      1/2 * (2 * α * (1 - α)) := by
  fin_cases i <;> cases b <;> simp [sum_pair, privateForecastsα, accα] <;> ring

theorem one_agree_pair :
    ∑ ω, ∑ s, (privateForecastsα α h0 h1).weight ω s * (if s 0 = s 1 then 1 else 0) =
      1 - 2 * α * (1 - α) := by
  simp [sum_pair, privateForecastsα, accα]; ring

theorem one_wrong_private (i : Fin 2) :
    ∑ ω, ∑ s, (privateForecastsα α h0 h1).weight ω s * (if s i = ω then 0 else 1) = 1 - α := by
  fin_cases i <;> simp [sum_pair, privateForecastsα, accα] <;> ring

theorem one_wrong_common (i : Fin 2) :
    ∑ ω, ∑ t, (commonForecastα α h0 h1).weight ω t * (if t i = ω then 0 else 1) = 1 - α := by
  fin_cases i <;> simp [sum_pair, commonForecastα, accα] <;> ring

/-! ### Upper bound -/

/-- The common forecast copies firm `j`'s forecast. -/
def copyCouplingα (j : Fin 2) : Coupling (privateForecastsα α h0 h1) (commonForecastα α h0 h1) where
  weight θ s t := if t 0 = s j ∧ t 1 = s j then (privateForecastsα α h0 h1).weight θ s else 0
  nonneg θ s t := by
    have := (privateForecastsα α h0 h1).nonneg θ s
    split_ifs <;> simp [this]
  left θ s := by
    obtain ⟨a, b, rfl⟩ := pair_cases s
    fin_cases j <;> cases a <;> cases b <;> simp [sum_pair]
  right θ t := by
    obtain ⟨a, b, rfl⟩ := pair_cases t
    fin_cases j <;> cases θ <;> cases a <;> cases b <;>
      simp [sum_pair, privateForecastsα, commonForecastα, accα] <;> ring

theorem agree_copyCoupling (i j : Fin 2) :
    agree (copyCouplingα h0 h1 j) i = if i = j then 1 else 1 - 2 * α * (1 - α) := by
  fin_cases i <;> fin_cases j <;>
    simp [agree, sum_pair, copyCouplingα, privateForecastsα, accα] <;> ring

end Fixed

section Mix
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S : I → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  {P Q : Information Ω (Profile S)}

/-- The even mixture of two couplings. -/
def halfCoupling (C D : Coupling P Q) : Coupling P Q where
  weight ω s t := (C.weight ω s t + D.weight ω s t) / 2
  nonneg ω s t := by have := C.nonneg ω s t; have := D.nonneg ω s t; positivity
  left ω s := by rw [← Finset.sum_div, Finset.sum_add_distrib, C.left, D.left]; ring
  right ω t := by rw [← Finset.sum_div, Finset.sum_add_distrib, C.right, D.right]; ring

theorem agree_half (C D : Coupling P Q) (i : I) :
    agree (halfCoupling C D) i = (agree C i + agree D i) / 2 := by
  have h : ∀ (p : Prop) [Decidable p] (a b : ℝ), (if p then (a + b) / 2 else 0) =
      ((if p then a else 0) + (if p then b else 0)) / 2 := by
    intro p _ a b; split_ifs <;> simp
  simp only [agree, halfCoupling, h, ← Finset.sum_div, Finset.sum_add_distrib]

theorem ind_eq_prod {n : ℕ} {X : Type} [DecidableEq X] (a b : Fin n → X) :
    (if a = b then (1 : ℝ) else 0) = ∏ k, if a k = b k then 1 else 0 := by
  rw [Fintype.prod_boole]
  simp [funext_iff]

/-- Agreement probabilities multiply across independently coupled markets. -/
theorem agree_powerCoupling (C : Coupling P Q) (n : ℕ) (i : I) :
    agree (powerCoupling C n) i = agree C i ^ n := by
  unfold agree
  have h1 : ∀ (θ : Fin n → Ω) (s t : Profile (fun i ↦ Fin n → S i)),
      (if t i = s i then (powerCoupling C n).weight θ s t else 0) =
        ∏ k, (fun k (u : Profile S) ↦ if u i = market s k i then
          C.weight (θ k) (market s k) u else 0) k (market t k) := by
    intro θ s t
    have e : (if t i = s i then (powerCoupling C n).weight θ s t else 0) =
        (if t i = s i then (1 : ℝ) else 0) * (powerCoupling C n).weight θ s t := by
      split_ifs <;> simp
    rw [e, ind_eq_prod]
    simp only [powerCoupling, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp_all
  have h2 : ∀ (θ : Fin n → Ω) (s : Profile (fun i ↦ Fin n → S i)),
      ∑ t, (if t i = s i then (powerCoupling C n).weight θ s t else 0) =
        ∏ k, ∑ u : Profile S, (if u i = market s k i then
          C.weight (θ k) (market s k) u else 0) := by
    intro θ s
    rw [Finset.sum_congr rfl (fun t _ ↦ h1 θ s t)]
    exact sum_prod_market (U := S) (fun k u ↦ if u i = market s k i then
      C.weight (θ k) (market s k) u else 0)
  simp_rw [h2]
  have := sum_power_eq (S := S) (fun (_ : Fin n) ω s ↦
    ∑ u : Profile S, if u i = s i then C.weight ω s u else 0)
  rw [this]
  simp

/-- The product sums of a power law factorize market by market. -/
theorem sum_power_mul_prod (P : Information Ω (Profile S)) (n : ℕ)
    (f : Fin n → Ω → Profile S → ℝ) :
    ∑ θ, ∑ s, (power P n).weight θ s * ∏ k, f k (θ k) (market s k) =
      ∏ k, ∑ ω, ∑ s, P.weight ω s * f k ω s := by
  have := sum_power_eq (S := S) (fun k ω s ↦ P.weight ω s * f k ω s)
  rw [← this]
  simp only [power, ← Finset.prod_mul_distrib]

/-- The law of one market under the power law. -/
theorem sum_power_single (P : Information Ω (Profile S)) (n : ℕ) (k : Fin n)
    (φ : Ω → Profile S → ℝ) :
    ∑ θ, ∑ s, (power P n).weight θ s * φ (θ k) (market s k) =
      ∑ ω, ∑ s, P.weight ω s * φ ω s := by
  have h := sum_power_mul_prod P n (fun j ω s ↦ if j = k then φ ω s else 1)
  have e1 : ∀ (θ : Fin n → Ω) (s : Profile (fun i ↦ Fin n → S i)),
      ∏ j, (if j = k then φ (θ j) (market s j) else 1) = φ (θ k) (market s k) := by
    intro θ s; rw [Fintype.prod_ite_eq']
  simp only [e1] at h
  rw [h]
  have e2 : ∀ j, ∑ ω, ∑ s, P.weight ω s * (if j = k then φ ω s else 1) =
      if j = k then ∑ ω, ∑ s, P.weight ω s * φ ω s else 1 := by
    intro j
    split_ifs
    · rfl
    · simp [P.total]
  simp only [e2, Fintype.prod_ite_eq']

end Mix

section Fixed2
variable {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)

/-- **Proposition 6.3, upper bound (statistical form).** `η_n ≤ ½ (1 - (1 - d)^n)`. -/
theorem eta_nearPerfect_le (n : ℕ) :
    eta (power (privateForecastsα α h0 h1) n) (power (commonForecastα α h0 h1) n) ≤
      (1 - (1 - 2 * α * (1 - α)) ^ n) / 2 := by
  have hd0 : 0 ≤ 1 - 2 * α * (1 - α) := by nlinarith
  have hd1 : 1 - 2 * α * (1 - α) ≤ 1 := by nlinarith
  have hp : (1 - 2 * α * (1 - α)) ^ n ≤ 1 := pow_le_one₀ hd0 hd1
  refine eta_le_of_agree (halfCoupling (powerCoupling (copyCouplingα h0 h1 0) n)
    (powerCoupling (copyCouplingα h0 h1 1) n)) (by linarith) fun i ↦ ?_
  rw [agree_half, agree_powerCoupling, agree_powerCoupling, agree_copyCoupling,
    agree_copyCoupling]
  fin_cases i <;> simp <;> linarith

/-- **Proposition 6.3, upper bound.** For every accuracy `α` and every `n`,
`R_n ≤ ½ (1 - (1 - d)^n)` with `d = 2 α (1 - α)`. -/
theorem marketCost_nearPerfect_le (n : ℕ) :
    marketCost (privateForecastsα α h0 h1) (commonForecastα α h0 h1) n ≤
      (1 - (1 - 2 * α * (1 - α)) ^ n) / 2 := by
  unfold marketCost cost
  rw [operational_eq_statistical _ _ (power_prior_eq (same_priorα h0 h1) n)]
  exact eta_nearPerfect_le h0 h1 n

end Fixed2

/-- **Table 1, upper-bound column.** In Example 3.5 (`α = 3/4`), `R_n ≤ ½ (1 - (5/8)^n)`. -/
theorem marketCost_leading_le (n : ℕ) :
    marketCost privateForecasts commonForecast n ≤ (1 - (5/8 : ℝ) ^ n) / 2 := by
  have h := marketCost_nearPerfect_le (α := 3/4) (by norm_num) (by norm_num) n
  rw [privateForecastsα_three_quarters, commonForecastα_three_quarters] at h
  convert h using 3
  norm_num

end PrivateForecast
end
