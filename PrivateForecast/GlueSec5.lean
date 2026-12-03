module

public import PrivateForecast.Sec4Rigidity
public import PrivateForecast.Sec5Brier

/-!
# Gluing for Section 5: unconditional Propositions 5.1 and 5.2(ii)

The Section 5 development (`Sec5Basic`, `Sec5Pair`, `Sec5Brier`) takes the gluing half of
Lemma 4.2 as an explicit hypothesis `hglue : ∀ E, LawsAgree P Q E → Compatible P Q E`. Here we
derive it from `compatible_of_margAt_eq` (Sec4Rigidity) and state the main results without it.

* `lawE_restr`: `lawE P E θ (restr E s) = margAt P E θ s`.
* `lawsAgree_iff_margAt_eq`, `compatible_of_lawsAgree` (the hypothesis `hglue`).
* `binaryForecast_isBinary`, `isBinary_binaryForecast`, `isBinary_iff_binaryForecast`:
  `IsBinary` (Sec5) vs. `BinaryForecast` (Definition 4.1).
* `Delta_pos'`, `dist_pos'`, `pairMinRegret_bounds'`, `tendsto_pairMinRegret'`,
  `tendsto_brierMinRegret'`: Propositions 5.1 and 5.2(ii) without `hglue`.
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

namespace Sec5

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem restr_eq_restr_iff (E : Finset I) (s t : I → Bool) :
    restr E t = restr E s ↔ ∀ i ∈ E, t i = s i := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [restr, hi] using this
  · intro h
    funext i
    by_cases hi : i ∈ E
    · simp [restr, hi, h i hi]
    · simp [restr, hi]

/-- The law of `(θ, s_E)` at `restr E s` is the `margAt` marginal at `s`. -/
theorem lawE_restr (P : Information Bool (Profile (fun _ : I ↦ Bool))) (E : Finset I)
    (θ : Bool) (s : I → Bool) : lawE P E θ (restr E s) = margAt P E θ s := by
  rw [lawE, margAt_eq_sum_ite]
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [restr_eq_restr_iff]

omit [Fintype I] in
theorem restr_restr (E : Finset I) (s : I → Bool) : restr E (restr E s) = restr E s := by
  funext i; by_cases hi : i ∈ E <;> simp [restr, hi]

/-- `lawE` vanishes off the image of `restr E`. -/
theorem lawE_of_ne (P : Information Bool (Profile (fun _ : I ↦ Bool))) (E : Finset I)
    (θ : Bool) {y : I → Bool} (hy : restr E y ≠ y) : lawE P E θ y = 0 := by
  refine sum_eq_zero fun s _ ↦ ?_
  refine ite_eq_right_iff.mpr fun h ↦ ?_
  subst h
  exact absurd (restr_restr E s) hy

theorem lawsAgree_iff_margAt_eq (P Q : Information Bool (Profile (fun _ : I ↦ Bool)))
    (E : Finset I) : LawsAgree P Q E ↔ ∀ θ s, margAt P E θ s = margAt Q E θ s := by
  constructor
  · intro h θ s
    rw [← lawE_restr, ← lawE_restr]
    exact h θ (restr E s)
  · intro h θ y
    by_cases hy : restr E y = y
    · rw [← hy, lawE_restr, lawE_restr]
      exact h θ y
    · rw [lawE_of_ne P E θ hy, lawE_of_ne Q E θ hy]

/-- **The gluing hypothesis `hglue` of Section 5** (Lemma 4.2(b), "⇐"): equal laws of
`(θ, s_E)` and `(θ, t_E)` make `E` compatible. No accuracy assumption is needed. -/
theorem compatible_of_lawsAgree (P Q : Information Bool (Profile (fun _ : I ↦ Bool)))
    (E : Finset I) (h : LawsAgree P Q E) : Compatible P Q E :=
  compatible_of_margAt_eq P Q E ((lawsAgree_iff_margAt_eq P Q E).mp h)

/-! ### `IsBinary` and `BinaryForecast` -/

theorem binaryForecast_isBinary {P : Information Bool (Profile (fun _ : I ↦ Bool))} {α : ℝ}
    (hP : BinaryForecast P α) : IsBinary P α := by
  intro i θ b
  rw [sum_obs_eq (hP.accuracy i) θ b, hP.prior]
  ring

theorem isBinary_binaryForecast [Nonempty I] {P : Information Bool (Profile (fun _ : I ↦ Bool))}
    {α : ℝ} (hP : IsBinary P α) (h1 : 1 / 2 < α) (h2 : α < 1) : BinaryForecast P α where
  half_lt := h1
  lt_one := h2
  prior := hP.prior (Classical.arbitrary I)
  accuracy i θ := by
    rw [hP i θ θ, hP.prior i θ]
    simp only [ite_true]
    ring

/-- For a nonempty set of players, `IsBinary P α` with `α ∈ (1/2, 1)` is exactly
Definition 4.1. (With `I = ∅`, `IsBinary` is vacuous and does not force the uniform prior.) -/
theorem isBinary_iff_binaryForecast [Nonempty I]
    {P : Information Bool (Profile (fun _ : I ↦ Bool))} {α : ℝ} :
    BinaryForecast P α ↔ IsBinary P α ∧ 1 / 2 < α ∧ α < 1 :=
  ⟨fun h ↦ ⟨binaryForecast_isBinary h, h.half_lt, h.lt_one⟩,
    fun ⟨h, h1, h2⟩ ↦ isBinary_binaryForecast h h1 h2⟩

/-! ### Unconditional Section 5 results -/

variable {P Q : Information Bool (Profile (fun _ : I ↦ Bool))}

/-- `∆ > 0` as soon as `𝓗 ≠ ∅` (no hypothesis needed). -/
theorem Delta_pos' (hH : (minimalBad P Q).Nonempty) : 0 < Delta P Q :=
  Delta_pos P Q (compatible_of_lawsAgree P Q) hH

theorem dist_pos' [Nonempty I] (hprior : P.prior = Q.prior) (hH : (minimalBad P Q).Nonempty) :
    0 < dist P Q :=
  dist_pos hprior (compatible_of_lawsAgree P Q) hH

/-- **Proposition 5.1, two-sided bounds**, unconditional:
`L - 2|𝓗| e^{-n∆²/8} - 4 b_n ≤ minimal regret ≤ R_n ≤ L` for `n ≥ 1`. -/
theorem pairMinRegret_bounds' [Nonempty I] {α : ℝ} (hP : IsBinary P α) (hQ : IsBinary Q α)
    (h1 : 1 / 2 < α) (h2 : α < 1) (hH : (minimalBad P Q).Nonempty) {n : ℕ} (hn : 0 < n) :
    limitValue P Q - 2 * (minimalBad P Q).card * Real.exp (-(n * Delta P Q ^ 2 / 8)) -
        4 * bn α (dist P Q) n ≤ pairMinRegret P Q α n ∧
      pairMinRegret P Q α n ≤ marketCost P Q n ∧ marketCost P Q n ≤ limitValue P Q :=
  pairMinRegret_bounds hP hQ h1 h2 (compatible_of_lawsAgree P Q) hH hn

/-- **Proposition 5.1, limit**, unconditional: for binary forecasting structures with the same
accuracy and `𝓗 ≠ ∅`, the minimal regret of the truthful outcome of the pair-forecast game
converges to `L`. -/
theorem tendsto_pairMinRegret' [Nonempty I] {α : ℝ} (hP : IsBinary P α) (hQ : IsBinary Q α)
    (h1 : 1 / 2 < α) (h2 : α < 1) (hH : (minimalBad P Q).Nonempty) :
    Tendsto (pairMinRegret P Q α) atTop (𝓝 (limitValue P Q)) :=
  tendsto_pairMinRegret hP hQ h1 h2 (compatible_of_lawsAgree P Q) hH

/-- **Proposition 5.2(ii), limit**, unconditional. -/
theorem tendsto_brierMinRegret' [Nonempty I] {α : ℝ} (hP : IsBinary P α) (hQ : IsBinary Q α)
    (h1 : 1 / 2 < α) (h2 : α < 1) (hH : (minimalBad P Q).Nonempty) :
    Tendsto (brierMinRegret P Q (α := α) (by linarith) h2.le) atTop (𝓝 (limitValue P Q)) :=
  tendsto_brierMinRegret hP hQ h1 h2 (compatible_of_lawsAgree P Q) hH

/-- Proposition 5.1 for structures given as in Definition 4.1. -/
theorem tendsto_pairMinRegret_of_binaryForecast [Nonempty I] {α : ℝ} (hP : BinaryForecast P α)
    (hQ : BinaryForecast Q α) (hH : (minimalBad P Q).Nonempty) :
    Tendsto (pairMinRegret P Q α) atTop (𝓝 (limitValue P Q)) :=
  tendsto_pairMinRegret' (binaryForecast_isBinary hP) (binaryForecast_isBinary hQ)
    hP.half_lt hP.lt_one hH

/-- Proposition 5.2(ii) for structures given as in Definition 4.1. -/
theorem tendsto_brierMinRegret_of_binaryForecast [Nonempty I] {α : ℝ} (hP : BinaryForecast P α)
    (hQ : BinaryForecast Q α) (hH : (minimalBad P Q).Nonempty) :
    Tendsto (brierMinRegret P Q (α := α) (by linarith [hP.half_lt]) hP.lt_one.le) atTop
      (𝓝 (limitValue P Q)) :=
  tendsto_brierMinRegret' (binaryForecast_isBinary hP) (binaryForecast_isBinary hQ)
    hP.half_lt hP.lt_one hH

end Sec5
end PrivateForecast
