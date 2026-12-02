module

public import PrivateForecast.Defs

/-!
# The covering value `β(𝒞)`

This file develops the combinatorics of the covering value
`β(𝒞) = max_{λ ∈ Δ(𝒞)} min_i λ{J ∈ 𝒞 : i ∈ J}` (`coverValue`) of a family `𝒞` of groups of
players, which governs the independent-market limit `L = 1 - β` of the paper
"Private forecasts across independent markets".

## Main results

* Basic API (`Lottery.cover_nonneg`, `Lottery.cover_le_one`, `le_coverValue`,
  `coverValue_le_one`, `coverValue_nonneg`, `exists_lottery_near`,
  `coverValue_eq_of_isGreatest`, `coverValue_le_of_forall_exists`, `coverValue_mono`).
* The averaging bound `coverValue_le_of_card_le`: if every member of `𝒞` has at most `k`
  players and there are `m` players, then `β(𝒞) ≤ k / m`, because
  `∑_i λ{J ∋ i} = E_λ |J| ≤ k`.
* The lower bound `le_coverValue_of_card_eq`: if every `k`-subset is in `𝒞` then
  `β(𝒞) ≥ k / m` (uniform lottery on the `k`-subsets); in particular `β(𝒞) ≥ 1 / m` when every
  singleton is in `𝒞` (`one_div_card_le_coverValue`), so that `L ≤ 1 - 1/m`
  (Corollary 4.4(b), `one_sub_coverValue_le`).
* Corollary 4.4(a): `coverValue (fun J ↦ J.card ≤ k) = k / m` (`coverValue_card_le`), together
  with the arithmetic fact that every rational in `[0, 1]` is of the form `1 - k / m`
  (`rat_eq_one_sub_div`).
* Corollary 3.3, the two-player trichotomy (`coverValue_trichotomy_of_card_two`,
  `coverValue_trichotomy_fin_two`): for a downward-closed family on two players, `β = 1` if the
  grand coalition is in `𝒞`, `β = 1/2` if only the singletons are, and `β = 0` if some player
  belongs to no member of `𝒞`.
* Example 4.6, the five-cycle: the family of independent sets of the cycle `C₅` has covering
  value `2/5` (`coverValue_fiveCycle`).
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast

section General
variable {I : Type} [Fintype I] [DecidableEq I] {𝒞 𝒟 : Finset I → Prop}

namespace Lottery

theorem cover_nonneg (lot : Lottery 𝒞) (i : I) : 0 ≤ lot.cover i :=
  Finset.sum_nonneg fun J _ ↦ by split_ifs; exacts [lot.nonneg J, le_rfl]

theorem cover_le_one (lot : Lottery 𝒞) (i : I) : lot.cover i ≤ 1 := by
  rw [← lot.total]
  exact Finset.sum_le_sum fun J _ ↦ by split_ifs; exacts [le_rfl, lot.nonneg J]

omit [DecidableEq I] in
/-- A lottery on `𝒞` forces `𝒞` to be nonempty. -/
theorem exists_mem (lot : Lottery 𝒞) : ∃ J, 𝒞 J := by
  by_contra h
  push Not at h
  have := lot.total
  rw [Finset.sum_eq_zero fun J _ ↦ lot.support J (h J)] at this
  exact zero_ne_one this

/-- The point mass on a member `J` of `𝒞`. -/
def pure (J : Finset I) (hJ : 𝒞 J) : Lottery 𝒞 where
  weight K := if K = J then 1 else 0
  nonneg K := by split_ifs <;> norm_num
  total := by simp
  support K hK := by
    have : K ≠ J := by
      rintro rfl
      exact hK hJ
    simp [this]

theorem pure_cover (J : Finset I) (hJ : 𝒞 J) (i : I) :
    (pure J hJ).cover i = if i ∈ J then 1 else 0 := by
  simp only [cover, pure]
  rw [Finset.sum_eq_single J (fun K _ hK ↦ by simp [hK]) (by simp)]
  simp

/-- A lottery on `𝒞` is a lottery on any larger family. -/
def mono (h : ∀ J, 𝒞 J → 𝒟 J) (lot : Lottery 𝒞) : Lottery 𝒟 where
  weight := lot.weight
  nonneg := lot.nonneg
  total := lot.total
  support J hJ := lot.support J fun h' ↦ hJ (h J h')

@[simp] theorem mono_cover (h : ∀ J, 𝒞 J → 𝒟 J) (lot : Lottery 𝒞) (i : I) :
    (lot.mono h).cover i = lot.cover i := rfl

/-- The uniform lottery on a nonempty finite collection `P` of members of `𝒞`. -/
def uniform (P : Finset (Finset I)) (hP : P.Nonempty) (h : ∀ J ∈ P, 𝒞 J) : Lottery 𝒞 where
  weight J := if J ∈ P then 1 / (P.card : ℝ) else 0
  nonneg J := by split_ifs <;> positivity
  total := by
    rw [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    have : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
    field_simp
  support J hJ := by simp [show J ∉ P from fun hm ↦ hJ (h J hm)]

theorem uniform_cover (P : Finset (Finset I)) (hP : P.Nonempty) (h : ∀ J ∈ P, 𝒞 J) (i : I) :
    (uniform P hP h).cover i = ((P.filter (i ∈ ·)).card : ℝ) / P.card := by
  have key : ∀ J : Finset I, (if i ∈ J then (uniform P hP h).weight J else 0) =
      if J ∈ P.filter (i ∈ ·) then 1 / (P.card : ℝ) else 0 := by
    intro J
    simp only [uniform, mem_filter]
    by_cases h1 : i ∈ J <;> by_cases h2 : J ∈ P <;> simp [h1, h2]
  rw [cover, Finset.sum_congr rfl fun J _ ↦ key J, Finset.sum_ite_mem, univ_inter, sum_const,
    nsmul_eq_mul, mul_one_div]

/-- The total coverage is the expected size of the drawn group. -/
theorem sum_cover (lot : Lottery 𝒞) : ∑ i, lot.cover i = ∑ J, lot.weight J * J.card := by
  unfold cover
  rw [Finset.sum_comm]
  refine sum_congr rfl fun J _ ↦ ?_
  rw [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

/-- If the weight of a group only depends on its size, every player has the same coverage. -/
theorem cover_eq_of_weight_card (lot : Lottery 𝒞) (f : ℕ → ℝ)
    (hf : ∀ J, lot.weight J = f J.card) (i j : I) : lot.cover i = lot.cover j := by
  unfold cover
  refine Fintype.sum_equiv (Equiv.swap i j).finsetCongr _ _ fun K ↦ ?_
  simp only [Equiv.finsetCongr_apply, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right, hf,
    card_map]

end Lottery

/-- Every coverage level is at most `1` (when there is at least one player). -/
theorem coverLevels_bddAbove [Nonempty I] : BddAbove (coverLevels 𝒞) := by
  refine ⟨1, ?_⟩
  rintro b ⟨lot, h⟩
  exact (h (Classical.arbitrary I)).trans (lot.cover_le_one _)

theorem zero_mem_coverLevels (lot : Lottery 𝒞) : (0 : ℝ) ∈ coverLevels 𝒞 :=
  ⟨lot, lot.cover_nonneg⟩

/-- `coverLevels 𝒞` is nonempty as soon as `𝒞` has a member (the point mass guarantees `0`). -/
theorem coverLevels_nonempty {J : Finset I} (hJ : 𝒞 J) : (coverLevels 𝒞).Nonempty :=
  ⟨0, zero_mem_coverLevels (Lottery.pure J hJ)⟩

theorem coverLevels_nonempty_of_empty (h : 𝒞 ∅) : (coverLevels 𝒞).Nonempty :=
  coverLevels_nonempty h

/-- A lottery guaranteeing `b` to every player shows `b ≤ β(𝒞)`. -/
theorem le_coverValue [Nonempty I] (lot : Lottery 𝒞) {b : ℝ} (h : ∀ i, b ≤ lot.cover i) :
    b ≤ coverValue 𝒞 :=
  le_csSup coverLevels_bddAbove ⟨lot, h⟩

/-- `β(𝒞) ≥ 0`, with no assumption at all (by the `sSup` conventions on `ℝ`). -/
theorem coverValue_nonneg : 0 ≤ coverValue 𝒞 := by
  unfold coverValue
  by_cases hb : BddAbove (coverLevels 𝒞)
  · rcases (coverLevels 𝒞).eq_empty_or_nonempty with he | ⟨b, lot, -⟩
    · rw [he, Real.sSup_empty]
    · exact le_csSup hb (zero_mem_coverLevels lot)
  · rw [Real.sSup_of_not_bddAbove hb]

theorem coverValue_le_one [Nonempty I] : coverValue 𝒞 ≤ 1 :=
  Real.sSup_le (fun _ ⟨lot, h⟩ ↦ (h (Classical.arbitrary I)).trans (lot.cover_le_one _))
    zero_le_one

/-- Upper-bound tool: if every lottery leaves some player with coverage at most `b ≥ 0`, then
`β(𝒞) ≤ b`. -/
theorem coverValue_le_of_forall_exists {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ lot : Lottery 𝒞, ∃ i, lot.cover i ≤ b) : coverValue 𝒞 ≤ b :=
  Real.sSup_le (fun _ ⟨lot, hl⟩ ↦ by
    obtain ⟨i, hi⟩ := h lot
    exact (hl i).trans hi) hb

/-- Upper-bound tool, version for a nonempty family (no sign condition on `b`). -/
theorem coverValue_le_of_forall_exists' {J : Finset I} (hJ : 𝒞 J) {b : ℝ}
    (h : ∀ lot : Lottery 𝒞, ∃ i, lot.cover i ≤ b) : coverValue 𝒞 ≤ b :=
  csSup_le (coverLevels_nonempty hJ) fun _ ⟨lot, hl⟩ ↦ by
    obtain ⟨i, hi⟩ := h lot
    exact (hl i).trans hi

/-- `β(𝒞)` is approximately attained. -/
theorem exists_lottery_near [Nonempty I] {J : Finset I} (hJ : 𝒞 J) {ε : ℝ} (hε : 0 < ε) :
    ∃ lot : Lottery 𝒞, ∀ i, coverValue 𝒞 - ε ≤ lot.cover i := by
  obtain ⟨b, ⟨lot, hlot⟩, hb⟩ :=
    exists_lt_of_lt_csSup (coverLevels_nonempty hJ) (sub_lt_self (coverValue 𝒞) hε)
  exact ⟨lot, fun i ↦ hb.le.trans (hlot i)⟩

theorem coverValue_eq_of_isGreatest {b : ℝ} (h : IsGreatest (coverLevels 𝒞) b) :
    coverValue 𝒞 = b :=
  h.csSup_eq

/-- `β` is monotone in the family. -/
theorem coverValue_mono [Nonempty I] (h : ∀ J, 𝒞 J → 𝒟 J) : coverValue 𝒞 ≤ coverValue 𝒟 :=
  Real.sSup_le (fun _ ⟨lot, hl⟩ ↦ le_coverValue (lot.mono h) fun i ↦ by simpa using hl i)
    coverValue_nonneg

/-- If the grand coalition is in `𝒞`, then `β(𝒞) = 1`. -/
theorem coverValue_eq_one_of_univ [Nonempty I] (h : 𝒞 univ) : coverValue 𝒞 = 1 :=
  le_antisymm coverValue_le_one
    (le_coverValue (Lottery.pure univ h) fun i ↦ by simp [Lottery.pure_cover])

/-- If some player belongs to no member of `𝒞`, then `β(𝒞) = 0`. -/
theorem coverValue_eq_zero_of_uncovered {i : I} (h : ∀ J, 𝒞 J → i ∉ J) : coverValue 𝒞 = 0 := by
  refine le_antisymm (coverValue_le_of_forall_exists le_rfl fun lot ↦ ⟨i, ?_⟩) coverValue_nonneg
  refine (Finset.sum_eq_zero fun J _ ↦ ?_).le
  split_ifs with hi
  · exact lot.support J fun hJ ↦ h J hJ hi
  · rfl

/-! ### The averaging bound -/

/-- **Averaging bound.** If every member of `𝒞` has at most `k` players and there are `m ≥ 1`
players, then `β(𝒞) ≤ k / m`. -/
theorem coverValue_le_of_card_le {k : ℕ} (hk : ∀ J, 𝒞 J → J.card ≤ k)
    (hm : 1 ≤ Fintype.card I) : coverValue 𝒞 ≤ (k : ℝ) / Fintype.card I := by
  have hm' : (0 : ℝ) < Fintype.card I := by exact_mod_cast hm
  refine coverValue_le_of_forall_exists (by positivity) fun lot ↦ ?_
  have hsum : ∑ i, lot.cover i ≤ ∑ _i : I, (k : ℝ) / Fintype.card I := by
    rw [lot.sum_cover, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hm'.ne', ← mul_one
      (k : ℝ), ← lot.total, mul_sum]
    refine sum_le_sum fun J _ ↦ ?_
    by_cases hJ : 𝒞 J
    · rw [mul_comm (lot.weight J)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk J hJ)) (lot.nonneg J)
    · simp [lot.support J hJ]
  obtain ⟨i, -, hi⟩ := exists_le_of_sum_le
    (univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hm)) hsum
  exact ⟨i, hi⟩

/-! ### Uniform lotteries on `k`-subsets -/

/-- **Lower bound.** If every `k`-subset is in `𝒞` and `k ≤ m = |I|`, then `β(𝒞) ≥ k / m`
(the uniform lottery on the `k`-subsets covers each player with probability
`C(m-1, k-1) / C(m, k) = k / m`). -/
theorem le_coverValue_of_card_eq [Nonempty I] {k : ℕ} (hk : k ≤ Fintype.card I)
    (h : ∀ J : Finset I, J.card = k → 𝒞 J) : (k : ℝ) / Fintype.card I ≤ coverValue 𝒞 := by
  have hne : (powersetCard k (univ : Finset I)).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using hk)
  let lot : Lottery 𝒞 := Lottery.uniform _ hne fun J hJ ↦ h J (mem_powersetCard_univ.mp hJ)
  let f : ℕ → ℝ := fun n ↦ if n = k then 1 / ((powersetCard k (univ : Finset I)).card : ℝ) else 0
  have hw : ∀ J, lot.weight J = f J.card := fun J ↦ by
    simp [lot, f, Lottery.uniform]
  have heq := lot.cover_eq_of_weight_card f hw
  have hm : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have htot : ∑ i, lot.cover i = k := by
    rw [lot.sum_cover, ← mul_one (k : ℝ), ← lot.total, mul_sum]
    refine sum_congr rfl fun J _ ↦ ?_
    rw [hw J]
    by_cases hJ : J.card = k <;> simp [f, hJ, mul_comm]
  refine le_coverValue lot fun i ↦ le_of_eq ?_
  have : ∑ j, lot.cover j = Fintype.card I * lot.cover i := by
    rw [sum_congr rfl fun j _ ↦ heq j i, sum_const, card_univ, nsmul_eq_mul]
  rw [div_eq_iff hm.ne', ← htot, this, mul_comm]

/-- If every singleton is in `𝒞`, then `β(𝒞) ≥ 1 / m`. -/
theorem one_div_card_le_coverValue [Nonempty I] (h : ∀ i, 𝒞 {i}) :
    1 / (Fintype.card I : ℝ) ≤ coverValue 𝒞 := by
  have := le_coverValue_of_card_eq (𝒞 := 𝒞) (k := 1) Fintype.card_pos fun J hJ ↦ by
    obtain ⟨i, rfl⟩ := card_eq_one.mp hJ
    exact h i
  simpa using this

/-- **Corollary 4.4(b), upper half.** If every singleton is in `𝒞`, then
`L = 1 - β(𝒞) ≤ 1 - 1 / m`. -/
theorem one_sub_coverValue_le [Nonempty I] (h : ∀ i, 𝒞 {i}) :
    1 - coverValue 𝒞 ≤ 1 - 1 / (Fintype.card I : ℝ) :=
  sub_le_sub_left (one_div_card_le_coverValue h) 1

/-- **Corollary 4.4(a).** For the family `𝒟_k` of groups of at most `k ≤ m` players,
`β(𝒟_k) = k / m`. -/
theorem coverValue_card_le [Nonempty I] {k : ℕ} (hk : k ≤ Fintype.card I) :
    coverValue (fun J : Finset I ↦ J.card ≤ k) = (k : ℝ) / Fintype.card I :=
  le_antisymm (coverValue_le_of_card_le (fun _ h ↦ h) Fintype.card_pos)
    (le_coverValue_of_card_eq hk fun _ h ↦ h.le)

/-- The family consisting of the empty group only has covering value `0`. -/
theorem coverValue_empty_only [Nonempty I] :
    coverValue (fun J : Finset I ↦ J = ∅) = 0 := by
  have := coverValue_card_le (I := I) (k := 0) (Nat.zero_le _)
  simpa [Finset.card_eq_zero] using this

/-- The limit value `1 - β(𝒟_k) = 1 - k / m`. -/
theorem one_sub_coverValue_card_le [Nonempty I] {k : ℕ} (hk : k ≤ Fintype.card I) :
    1 - coverValue (fun J : Finset I ↦ J.card ≤ k) = 1 - (k : ℝ) / Fintype.card I := by
  rw [coverValue_card_le hk]

end General

/-- Every rational `r ∈ [0, 1]` is of the form `1 - k / m` with `0 ≤ k ≤ m` and `m ≥ 1`. -/
theorem rat_eq_one_sub_div {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ k m : ℕ, 1 ≤ m ∧ k ≤ m ∧ r = 1 - (k : ℚ) / m := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = r.num := ⟨r.num.toNat, Int.toNat_of_nonneg
    (Rat.num_nonneg.mpr h0)⟩
  have hd : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hr : r = (n : ℚ) / r.den := by
    conv_lhs => rw [← Rat.num_div_den r]
    rw [← hn]
    rfl
  have hnd : n ≤ r.den := by
    have : (n : ℚ) / r.den ≤ 1 := hr ▸ h1
    rw [div_le_one hd] at this
    exact_mod_cast this
  refine ⟨r.den - n, r.den, r.den_pos, Nat.sub_le _ _, ?_⟩
  rw [Nat.cast_sub hnd, sub_div, div_self hd.ne', sub_sub_cancel, ← hr]

/-- Real-valued form of `rat_eq_one_sub_div`. -/
theorem rat_cast_eq_one_sub_div {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ k m : ℕ, 1 ≤ m ∧ k ≤ m ∧ (r : ℝ) = 1 - (k : ℝ) / m := by
  obtain ⟨k, m, hm, hk, rfl⟩ := rat_eq_one_sub_div h0 h1
  exact ⟨k, m, hm, hk, by push_cast; ring⟩

/-- Conversely, `1 - k / m` with `k ≤ m`, `m ≥ 1` is a rational in `[0, 1]`. -/
theorem one_sub_div_mem {k m : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    0 ≤ 1 - (k : ℚ) / m ∧ 1 - (k : ℚ) / m ≤ 1 := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  refine ⟨sub_nonneg.mpr ((div_le_one hm').mpr (by exact_mod_cast hk)), ?_⟩
  have : 0 ≤ (k : ℚ) / m := by positivity
  linarith

/-! ### Two players (Corollary 3.3) -/

section TwoPlayers
variable {I : Type} [Fintype I] [DecidableEq I] {𝒞 : Finset I → Prop}

/-- With two players, if every singleton is in `𝒞` but the grand coalition is not, then
`β(𝒞) = 1/2`. -/
theorem coverValue_eq_half_of_card_two (hI : Fintype.card I = 2) (hs : ∀ i, 𝒞 {i})
    (hu : ¬ 𝒞 univ) : coverValue 𝒞 = 1 / 2 := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  refine le_antisymm ?_ ?_
  · have hk : ∀ J, 𝒞 J → J.card ≤ 1 := fun J hJ ↦ by
      by_contra hc
      have h2 : J.card = Fintype.card I := le_antisymm (card_le_univ J) (by omega)
      exact hu (eq_univ_of_card J h2 ▸ hJ)
    simpa [hI] using coverValue_le_of_card_le hk (by omega)
  · simpa [hI] using one_div_card_le_coverValue hs

/-- **Corollary 3.3 (two-player trichotomy).** For a downward-closed family `𝒞` on two players,
exactly one of the following describes `β(𝒞)`: the grand coalition is in `𝒞` and `β = 1`;
all singletons but not the grand coalition are in `𝒞` and `β = 1/2`; or some player belongs to no
member of `𝒞` and `β = 0`. -/
theorem coverValue_trichotomy_of_card_two (hI : Fintype.card I = 2)
    (hdown : ∀ J K, K ⊆ J → 𝒞 J → 𝒞 K) :
    (𝒞 univ ∧ coverValue 𝒞 = 1) ∨
      ((∀ i, 𝒞 {i}) ∧ ¬ 𝒞 univ ∧ coverValue 𝒞 = 1 / 2) ∨
      ((∃ i, ∀ J, 𝒞 J → i ∉ J) ∧ coverValue 𝒞 = 0) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  by_cases hu : 𝒞 univ
  · exact Or.inl ⟨hu, coverValue_eq_one_of_univ hu⟩
  by_cases hs : ∀ i, 𝒞 {i}
  · exact Or.inr (Or.inl ⟨hs, hu, coverValue_eq_half_of_card_two hI hs hu⟩)
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  have hJ : ∀ J, 𝒞 J → i ∉ J := fun J hJ hiJ ↦ hi (hdown J {i} (singleton_subset_iff.mpr hiJ) hJ)
  exact Or.inr (Or.inr ⟨⟨i, hJ⟩, coverValue_eq_zero_of_uncovered hJ⟩)

/-- **Corollary 3.3** for `I = Fin 2`. -/
theorem coverValue_trichotomy_fin_two {𝒞 : Finset (Fin 2) → Prop}
    (hdown : ∀ J K, K ⊆ J → 𝒞 J → 𝒞 K) :
    (𝒞 univ ∧ coverValue 𝒞 = 1) ∨
      ((∀ i, 𝒞 {i}) ∧ ¬ 𝒞 univ ∧ coverValue 𝒞 = 1 / 2) ∨
      ((∃ i, ∀ J, 𝒞 J → i ∉ J) ∧ coverValue 𝒞 = 0) :=
  coverValue_trichotomy_of_card_two (Fintype.card_fin 2) hdown

end TwoPlayers

/-! ### The five-cycle (Example 4.6) -/

/-- Independent sets of the five-cycle `0 ~ 1 ~ 2 ~ 3 ~ 4 ~ 0`: no two members are adjacent,
i.e. no `a, b ∈ J` with `b = a + 1 (mod 5)`. -/
def fiveCycleIndep (J : Finset (Fin 5)) : Prop := ∀ a ∈ J, ∀ b ∈ J, b ≠ a + 1

instance : DecidablePred fiveCycleIndep := fun J ↦ by
  unfold fiveCycleIndep; infer_instance

/-- The five "diagonal" pairs `{k, k + 2}`. -/
def fiveCyclePairs : Finset (Finset (Fin 5)) := {{0, 2}, {1, 3}, {2, 4}, {3, 0}, {4, 1}}

theorem fiveCycleIndep_card_le (J : Finset (Fin 5)) (hJ : fiveCycleIndep J) : J.card ≤ 2 := by
  revert J
  decide

/-- **Example 4.6.** The independent sets of the five-cycle have covering value `2/5`. -/
theorem coverValue_fiveCycle : coverValue fiveCycleIndep = 2 / 5 := by
  refine le_antisymm ?_ ?_
  · simpa using coverValue_le_of_card_le fiveCycleIndep_card_le (by simp)
  · have hP : fiveCyclePairs.Nonempty := ⟨{0, 2}, by decide⟩
    have hmem : ∀ J ∈ fiveCyclePairs, fiveCycleIndep J := by decide
    have hcard : fiveCyclePairs.card = 5 := by decide
    have hfil : ∀ i : Fin 5, (fiveCyclePairs.filter (i ∈ ·)).card = 2 := by decide
    refine le_coverValue (Lottery.uniform _ hP hmem) fun i ↦ ?_
    rw [Lottery.uniform_cover, hfil, hcard]
    norm_num

end PrivateForecast
end
