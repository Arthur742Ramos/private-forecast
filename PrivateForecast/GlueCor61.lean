module

public import PrivateForecast.GlueSec5
public import PrivateForecast.Sec4Realization

/-!
# Corollary 6.1, second half

For the perturbation `ν_ε` of Theorem 4.3 (`Realization.target`), with `𝒟` downward closed,
containing every singleton and with `𝓗 ≠ ∅`:

* `tvE_realization`: for `E ∈ 𝓗`, `TV(μ_{θ,s_E}, ν_{θ,t_E}) = 2^m ε / 2 = 2^{m-1} ε` exactly.
* `minimalBad_realization`: the minimal non-compatible groups are exactly `𝓗`.
* `Delta_realization`: `∆ = 2^{m-1} ε`.
* `tendsto_pairMinRegret_realization`, `tendsto_marketCost_realization_large`:
  **Corollary 6.1, second half.** If `n ε_n² → ∞` then the minimal regret in the pair-forecast
  games of Proposition 5.1 calibrated to `ε_n` (i.e. with `d_n = ∆_n / (2 max_{E∈𝓗}|E|)`)
  and `R_n = R(μ^{⊗n}, ν_{ε_n}^{⊗n})` both converge to `L(𝒟) = 1 - β(𝒟)`.
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS Sec5

namespace Realization

variable {m : ℕ}

theorem sum_restr_eq_ite (f : (Fin m → Bool) → ℝ) (E : Finset (Fin m)) (y : Fin m → Bool) :
    (∑ s, if restr E s = y then f s else 0) = if restr E y = y then marginal f E y else 0 := by
  by_cases hy : restr E y = y
  · simp only [hy, ↓reduceIte]
    rw [marginal, sum_filter]
    refine sum_congr rfl fun s _ ↦ ?_
    have : restr E s = y ↔ ∀ i ∈ E, s i = y i := by
      conv_lhs => rw [← hy]
      exact restr_eq_restr_iff E y s
    simp only [this]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    refine sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    subst h
    exact absurd (restr_restr E s) hy

theorem lawE_eq_ite (P : Information Bool (Fin m → Bool)) (E : Finset (Fin m)) (θ : Bool)
    (y : Fin m → Bool) :
    lawE P E θ y = if restr E y = y then marginal (P.weight θ) E y else 0 :=
  sum_restr_eq_ite (P.weight θ) E y

theorem marginal_one (E : Finset (Fin m)) (y : Fin m → Bool) :
    marginal (fun _ ↦ (1 : ℝ)) E y = 2 ^ (m - E.card) := by
  have hw : walsh (∅ : Finset (Fin m)) = fun _ ↦ 1 := funext fun _ ↦ by simp [walsh]
  have := marginal_walsh ∅ E y
  rw [hw] at this
  simpa using this

/-- There are `2^{|E|}` profiles fixed by `restr E`: `Σ_y 1{restr E y = y} 2^{m-|E|} = 2^m`. -/
theorem sum_fixed (E : Finset (Fin m)) :
    ∑ y : Fin m → Bool, (if restr E y = y then (2 : ℝ) ^ (m - E.card) else 0) = 2 ^ m := by
  have h : ∀ y : Fin m → Bool, (if restr E y = y then (2 : ℝ) ^ (m - E.card) else 0) =
      ∑ s, if restr E s = y then (1 : ℝ) else 0 := by
    intro y
    rw [sum_restr_eq_ite (fun _ ↦ (1 : ℝ)), marginal_one]
  simp_rw [h]
  rw [sum_comm]
  simp

theorem tendsto_exp_neg_mul {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n ↦ Real.exp (-(c * x n))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hx.const_mul_atTop hc))

section Cor
variable (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) (D : Finset (Fin m) → Prop)
    [DecidablePred D] (h0 : D ∅)

/-- **TV in the proof of Corollary 6.1.** For `E ∈ 𝓗`,
`TV(μ_{θ,s_E}, ν_{θ,t_E}) = 2^m ε / 2 = 2^{m-1} ε` (the paper's constant is exact). -/
theorem tvE_realization (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ)) {E : Finset (Fin m)}
    (hE : E ∈ minimalOut D) :
    tvE (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε) E = 2 ^ m / 2 * ε := by
  have hpt : ∀ θ (y : Fin m → Bool),
      |lawE (source α hα hα1) E θ y - lawE (target α hα hα1 D h0 ε hε0 hε) E θ y| =
        ε / 2 * (if restr E y = y then (2 : ℝ) ^ (m - E.card) else 0) := by
    intro θ y
    rw [lawE_eq_ite, lawE_eq_ite]
    by_cases hy : restr E y = y
    · simp only [hy, ite_true]
      rw [abs_sub_comm, marginal_target_sub_source α hα hα1 D h0 ε hε0 hε hE θ y]
      have hb : |bsign θ| = 1 := by unfold bsign; split_ifs <;> simp
      rw [abs_div, abs_mul, abs_mul, abs_mul, hb, abs_walsh, abs_of_pos hε0, abs_two,
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (m - E.card))]
      ring
    · simp [hy]
  unfold tvE tv
  rw [Fintype.sum_prod_type]
  simp only [hpt, ← mul_sum, sum_fixed]
  simp only [Fintype.sum_bool]
  ring

variable (hdown : ∀ A B, A ⊆ B → D B → D A)
include hdown

/-- The minimal non-compatible groups of `(μ, ν_ε)` are exactly `𝓗`. -/
theorem minimalBad_realization (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ)) :
    minimalBad (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε) = minimalOut D := by
  ext E
  rw [mem_minimalBad, compatible_target_iff α hα hα1 D h0 ε hε0 hε hdown]
  simp only [minimalOut, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun F hF ↦ (compatible_target_iff α hα hα1 D h0 ε hε0 hε hdown F).mp (h2 F hF)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun F hF ↦ (compatible_target_iff α hα hα1 D h0 ε hε0 hε hdown F).mpr (h2 F hF)⟩

/-- `∆ = 2^{m-1} ε` for the perturbation of Theorem 4.3 (when `𝓗 ≠ ∅`). -/
theorem Delta_realization (hH : (minimalOut D).Nonempty) (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ)) :
    Delta (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε) = 2 ^ m / 2 * ε := by
  have hmb := minimalBad_realization α hα hα1 D h0 hdown ε hε0 hε
  have hH' : (minimalBad (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε)).Nonempty := by
    rw [hmb]; exact hH
  obtain ⟨E, hE⟩ := hH'
  refine le_antisymm ?_ ?_
  · refine (Delta_le _ _ hE).trans (le_of_eq ?_)
    rw [hmb] at hE
    exact tvE_realization α hα hα1 D h0 ε hε0 hε hE
  · unfold Delta
    have hne : (minimalBad (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε)).Nonempty := ⟨E, hE⟩
    simp only [hne, ↓reduceDIte]
    refine Finset.le_inf' _ _ fun F hF ↦ le_of_eq ?_
    rw [hmb] at hF
    exact (tvE_realization α hα hα1 D h0 ε hε0 hε hF).symm

variable (hsing : ∀ i, D {i})
include hsing

/-- **Corollary 6.1, second half (contracts).** Let `𝒟` be downward closed, contain every
singleton, and have `𝓗 ≠ ∅`; let `ε_n` be admissible with `n ε_n² → ∞`. Then the minimal
regret of the truthful outcome of the pair-forecast games of Proposition 5.1 calibrated to
`ε_n` (distance threshold `d_n = 2^{m-1} ε_n / (2 max_{E∈𝓗} |E|)`) converges to
`L(𝒟) = 1 - β(𝒟)`. (`Nonempty (Fin m)` follows from `𝓗 ≠ ∅` and `∅ ∈ 𝒟`.) -/
theorem tendsto_pairMinRegret_realization [Nonempty (Fin m)] (hH : (minimalOut D).Nonempty)
    (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n)
    (hε : ∀ n, ε n < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop atTop) :
    Tendsto (fun n ↦ pairMinRegret (source α hα hα1)
        (target α hα hα1 D h0 (ε n) (hε0 n) (hε n)) α n) atTop (𝓝 (1 - coverValue D)) ∧
      Tendsto (fun n ↦ marketCost (source α hα hα1)
        (target α hα hα1 D h0 (ε n) (hε0 n) (hε n)) n) atTop (𝓝 (1 - coverValue D)) := by
  set M : ℕ := (minimalOut D).sup Finset.card
  set L := 1 - coverValue D
  set K : ℝ := 2 * (minimalOut D).card
  set c1 : ℝ := (2 ^ m / 2) ^ 2 / 8
  set c2 : ℝ := 2 * ((2 * α - 1) * (2 ^ m / 2) / (2 * M) / 4) ^ 2
  have hMpos : 0 < M := by
    obtain ⟨E, hE⟩ := hH
    exact lt_of_lt_of_le (nonempty_of_mem_minimalOut h0 hE).card_pos
      (Finset.le_sup (f := Finset.card) hE)
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by
    have : 0 < 2 * α - 1 := by linarith
    have : (0 : ℝ) < M := by exact_mod_cast hMpos
    positivity
  have hP : IsBinary (source (m := m) α hα hα1) α :=
    binaryForecast_isBinary (source_binaryForecast α hα hα1)
  -- the explicit lower bound and its limit
  have hlow : Tendsto (fun n : ℕ ↦ L - K * Real.exp (-(c1 * ((n : ℝ) * ε n ^ 2))) -
      4 * Real.exp (-(c2 * ((n : ℝ) * ε n ^ 2)))) atTop (𝓝 L) := by
    have h := ((tendsto_const_nhds (x := L)).sub
      ((tendsto_exp_neg_mul hlim hc1).const_mul K)).sub
      ((tendsto_exp_neg_mul hlim hc2).const_mul 4)
    simpa using h
  have hb : ∀ n : ℕ, 0 < n →
      (L - K * Real.exp (-(c1 * ((n : ℝ) * ε n ^ 2))) -
        4 * Real.exp (-(c2 * ((n : ℝ) * ε n ^ 2))) ≤
        pairMinRegret (source α hα hα1) (target α hα hα1 D h0 (ε n) (hε0 n) (hε n)) α n) ∧
      pairMinRegret (source α hα hα1) (target α hα hα1 D h0 (ε n) (hε0 n) (hε n)) α n ≤
        marketCost (source α hα hα1) (target α hα hα1 D h0 (ε n) (hε0 n) (hε n)) n ∧
      marketCost (source α hα hα1) (target α hα hα1 D h0 (ε n) (hε0 n) (hε n)) n ≤ L := by
    intro n hn
    set Q := target α hα hα1 D h0 (ε n) (hε0 n) (hε n)
    have hQ : IsBinary Q α :=
      binaryForecast_isBinary (target_binaryForecast α hα hα1 D h0 _ _ _ hdown hsing)
    have hmb := minimalBad_realization α hα hα1 D h0 hdown (ε n) (hε0 n) (hε n)
    have hH' : (minimalBad (source α hα hα1) Q).Nonempty := by rw [hmb]; exact hH
    have hD := Delta_realization α hα hα1 D h0 hdown hH (ε n) (hε0 n) (hε n)
    have hL := limitValue_target α hα hα1 D h0 (ε n) (hε0 n) (hε n) hdown
    obtain ⟨h1, h2, h3⟩ := pairMinRegret_bounds' hP hQ hα hα1 hH' hn
    rw [hL] at h1 h3
    refine ⟨le_trans (le_of_eq ?_) h1, h2, h3⟩
    have hmax : maxBad (source α hα hα1) Q = M := by rw [maxBad, hmb]
    have e1 : Real.exp (-(c1 * ((n : ℝ) * ε n ^ 2))) =
        Real.exp (-(n * Delta (source α hα hα1) Q ^ 2 / 8)) := by
      rw [hD]; congr 1; ring
    have e2 : Real.exp (-(c2 * ((n : ℝ) * ε n ^ 2))) = bn α (dist (source α hα hα1) Q) n := by
      rw [bn, epsStar, Sec5.dist, hD, hmax]; congr 1; ring
    rw [e1, e2, hmb]
  constructor
  · exact tendsto_squeeze hlow (fun n hn ↦ (hb n hn).1)
      (fun n hn ↦ (hb n hn).2.1.trans (hb n hn).2.2)
  · exact tendsto_squeeze hlow (fun n hn ↦ (hb n hn).1.trans (hb n hn).2.1)
      (fun n hn ↦ (hb n hn).2.2)

/-- **Corollary 6.1, second half.** If `𝒟` is downward closed, contains every singleton and
`𝓗 ≠ ∅`, and `n ε_n² → ∞`, then `R_n = R(μ^{⊗n}, ν_{ε_n}^{⊗n}) → L(𝒟) = 1 - β(𝒟)`. -/
theorem tendsto_marketCost_realization_large (hH : (minimalOut D).Nonempty)
    (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n)
    (hε : ∀ n, ε n < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop atTop) :
    Tendsto (fun n ↦ marketCost (source α hα hα1)
      (target α hα hα1 D h0 (ε n) (hε0 n) (hε n)) n) atTop (𝓝 (1 - coverValue D)) := by
  obtain ⟨E, hE⟩ := hH
  obtain ⟨i, -⟩ := nonempty_of_mem_minimalOut h0 hE
  have : Nonempty (Fin m) := ⟨i⟩
  exact (tendsto_pairMinRegret_realization α hα hα1 D h0 hdown hsing ⟨E, hE⟩ ε hε0 hε
    hlim).2

end Cor

end Realization
end PrivateForecast
