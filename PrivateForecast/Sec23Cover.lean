module

public import PrivateForecast.Covering
public import PrivateForecast.Sec23LP
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Section 3.1: attainment and rationality of `β`, fractional covering number

For a family `𝒞` of groups of a finite player set:

* `exists_optimal_lottery`: the supremum defining `β(𝒞)` (`coverValue`) is attained, i.e. it is a
  maximum: some lottery on `𝒞` covers every player with probability at least `β(𝒞)`
  (`isGreatest_coverLevels`).
* `coverValue_rat`: `β(𝒞)` is a rational number (value of a finite LP with `0`–`1` data); hence
  `limitValue_rat`: `L(μ, ν)` is rational for all finite structures, rational or not.
* `fracCoverNumber 𝒞`: the fractional covering number (minimum total weight of a nonnegative
  weighting of the members of `𝒞` giving every player total weight `≥ 1`);
  `fracCoverNumber_eq`: when every player lies in some member of `𝒞` (e.g. all singletons are in
  `𝒞`), `fracCoverNumber 𝒞 = 1 / β(𝒞)` (and the minimum is attained).
* `fracChromaticNumber G`: the fractional chromatic number `χ_f(G)` of a finite simple graph
  (fractional covering number by independent sets); `coverValue_indep`: `β = 1 / χ_f(G)`;
  `limitValue_eq_of_graph`: if the compatible groups are exactly the independent sets of `G`, then
  `L = 1 - 1 / χ_f(G)` (combinatorial part of Proposition 4.5);
  `fracCoverNumber_fiveCycle`: `χ_f(C₅) = 5/2`.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast

section Attain
variable {I : Type} [Fintype I] [DecidableEq I] {𝒞 : Finset I → Prop}

/-- The lotteries on `𝒞`, as a set of weight vectors. -/
def lotterySet (𝒞 : Finset I → Prop) : Set (Finset I → ℝ) :=
  {w | (∀ J, 0 ≤ w J) ∧ ∑ J, w J = 1 ∧ ∀ J, ¬ 𝒞 J → w J = 0}

theorem isCompact_lotterySet : IsCompact (lotterySet 𝒞) := by
  have hsub : lotterySet 𝒞 ⊆ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
    rintro w ⟨h0, h1, -⟩ J -
    refine ⟨h0 J, ?_⟩
    rw [← h1]
    exact Finset.single_le_sum (fun J _ ↦ h0 J) (mem_univ J)
  have hcl : IsClosed (lotterySet 𝒞) := by
    have e : lotterySet 𝒞 = (⋂ J, {w : Finset I → ℝ | 0 ≤ w J}) ∩
        ({w | ∑ J, w J = 1} ∩ ⋂ J, ⋂ (_ : ¬ 𝒞 J), {w : Finset I → ℝ | w J = 0}) := by
      ext w; simp [lotterySet]
    rw [e]
    refine (isClosed_iInter fun J ↦ isClosed_le continuous_const (continuous_apply J)).inter
      ((isClosed_eq (continuous_finsetSum _ fun J _ ↦ continuous_apply J)
        continuous_const).inter
      (isClosed_iInter fun J ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply J) continuous_const))
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hcl hsub

/-- The lottery with weight vector `w ∈ lotterySet 𝒞`. -/
def lotteryOf {w : Finset I → ℝ} (hw : w ∈ lotterySet 𝒞) : Lottery 𝒞 where
  weight := w
  nonneg := hw.1
  total := hw.2.1
  support := hw.2.2

theorem lottery_mem (lot : Lottery 𝒞) : lot.weight ∈ lotterySet 𝒞 :=
  ⟨lot.nonneg, lot.total, lot.support⟩

/-- **`β` is attained.** If `𝒞` has a member, some lottery on `𝒞` covers every player with
probability at least `β(𝒞)`. -/
theorem exists_optimal_lottery {J₀ : Finset I} (hJ₀ : 𝒞 J₀) :
    ∃ lot : Lottery 𝒞, ∀ i, coverValue 𝒞 ≤ lot.cover i := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨Lottery.pure J₀ hJ₀, fun i ↦ isEmptyElim i⟩
  let f : (Finset I → ℝ) → ℝ := fun w ↦
    univ.inf' univ_nonempty (fun i ↦ ∑ J, if i ∈ J then w J else 0)
  have hf : Continuous f := Continuous.finset_inf'_apply
    (f := fun i (w : Finset I → ℝ) ↦ ∑ J, if i ∈ J then w J else 0) univ_nonempty fun i _ ↦
    continuous_finsetSum _ fun J _ ↦ by
      by_cases h : i ∈ J
      · simp only [h, ite_true]; exact continuous_apply J
      · simp only [h, ite_false]; exact continuous_const
  have hne : (lotterySet 𝒞).Nonempty := ⟨_, lottery_mem (Lottery.pure J₀ hJ₀)⟩
  obtain ⟨w, hw, hmax⟩ := isCompact_lotterySet.exists_isMaxOn hne hf.continuousOn
  refine ⟨lotteryOf hw, fun i ↦ ?_⟩
  have hfi : f w ≤ (lotteryOf hw).cover i :=
    Finset.inf'_le (fun i ↦ ∑ J, if i ∈ J then w J else 0) (mem_univ i)
  refine le_trans ?_ hfi
  refine csSup_le (coverLevels_nonempty hJ₀) ?_
  rintro b ⟨lot, hlot⟩
  have h1 : b ≤ f lot.weight := Finset.le_inf' _ _ fun i _ ↦ hlot i
  exact h1.trans (hmax (lottery_mem lot))

theorem isGreatest_coverLevels [Nonempty I] {J₀ : Finset I} (hJ₀ : 𝒞 J₀) :
    IsGreatest (coverLevels 𝒞) (coverValue 𝒞) := by
  obtain ⟨lot, h⟩ := exists_optimal_lottery hJ₀
  exact ⟨⟨lot, h⟩, fun b hb ↦ le_csSup coverLevels_bddAbove hb⟩

end Attain

section Rational
variable {I : Type} [Fintype I] [DecidableEq I]

open LP

theorem rat_cast_ite (p : Prop) [Decidable p] (x y : ℚ) :
    ((if p then x else y : ℚ) : ℝ) = if p then (x : ℝ) else (y : ℝ) := by
  split_ifs <;> rfl

/-- **`β` is rational.** For every family `𝒞` on a finite player set, `β(𝒞) ∈ ℚ`. -/
theorem coverValue_rat (𝒞 : Finset I → Prop) : ∃ q : ℚ, coverValue 𝒞 = q := by
  classical
  -- degenerate cases
  rcases isEmpty_or_nonempty I with hI | hI
  · refine ⟨0, ?_⟩
    unfold coverValue
    by_cases hb : BddAbove (coverLevels 𝒞)
    · rcases (coverLevels 𝒞).eq_empty_or_nonempty with he | ⟨b, lot, -⟩
      · rw [he, Real.sSup_empty]; simp
      · exfalso
        obtain ⟨u, hu⟩ := hb
        have := hu (show u + 1 ∈ coverLevels 𝒞 from ⟨lot, fun i ↦ isEmptyElim i⟩)
        linarith
    · rw [Real.sSup_of_not_bddAbove hb]; simp
  by_cases hC : ∃ J, 𝒞 J
  swap
  · refine ⟨0, ?_⟩
    push Not at hC
    have : coverLevels 𝒞 = ∅ := by
      ext b
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨lot, -⟩
      obtain ⟨J, hJ⟩ := lot.exists_mem
      exact hC J hJ
    unfold coverValue
    rw [this, Real.sSup_empty]; simp
  obtain ⟨J₀, hJ₀⟩ := hC
  obtain ⟨lot, hlot⟩ := exists_optimal_lottery hJ₀
  -- the linear program: variables `none ↦ t`, `some J ↦ λ_J`
  let K := Finset I ⊕ Finset I ⊕ I ⊕ Bool
  let a : K → Option (Finset I) → ℚ := fun k j ↦
    match k, j with
    | Sum.inl J, some J' => if J' = J then -1 else 0
    | Sum.inl _, none => 0
    | Sum.inr (Sum.inl J), some J' => if J' = J ∧ ¬ 𝒞 J then 1 else 0
    | Sum.inr (Sum.inl _), none => 0
    | Sum.inr (Sum.inr (Sum.inl i)), some J' => if i ∈ J' then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl _)), none => 1
    | Sum.inr (Sum.inr (Sum.inr true)), some _ => 1
    | Sum.inr (Sum.inr (Sum.inr false)), some _ => -1
    | Sum.inr (Sum.inr (Sum.inr _)), none => 0
  let b : K → ℚ := fun k ↦
    match k with
    | Sum.inr (Sum.inr (Sum.inr true)) => 1
    | Sum.inr (Sum.inr (Sum.inr false)) => -1
    | _ => 0
  let c : Option (Finset I) → ℚ := fun j ↦ if j = none then 1 else 0
  have hlin : ∀ (k : K) (y : Option (Finset I) → ℝ),
      lin (a k) y = (a k none : ℝ) * y none + ∑ J, (a k (some J) : ℝ) * y (some J) := by
    intro k y; simp [lin, Fintype.sum_option]
  have hc : ∀ y : Option (Finset I) → ℝ, lin c y = y none := by
    intro y; simp [lin, Fintype.sum_option, c]
  -- formulas for each constraint
  have hA1 : ∀ J y, lin (a (Sum.inl J)) y = -y (some J) := by
    intro J y; rw [hlin]; simp [a, rat_cast_ite, ite_mul]
  have hA2 : ∀ J y, lin (a (Sum.inr (Sum.inl J))) y = if 𝒞 J then 0 else y (some J) := by
    intro J y; rw [hlin]; by_cases h : 𝒞 J <;> simp [a, h, rat_cast_ite, ite_mul]
  have hA3 : ∀ i y, lin (a (Sum.inr (Sum.inr (Sum.inl i)))) y =
      y none - ∑ J, if i ∈ J then y (some J) else 0 := by
    intro i y; rw [hlin]; simp [a, sub_eq_add_neg, ← Finset.sum_neg_distrib, rat_cast_ite, ite_mul]
    exact Finset.sum_congr rfl fun J _ ↦ by split_ifs <;> simp
  have hA4 : ∀ y, lin (a (Sum.inr (Sum.inr (Sum.inr true)))) y = ∑ J, y (some J) := by
    intro y; rw [hlin]; simp [a]
  have hA5 : ∀ y, lin (a (Sum.inr (Sum.inr (Sum.inr false)))) y = -∑ J, y (some J) := by
    intro y; rw [hlin]; simp [a, Finset.sum_neg_distrib]
  -- pointedness
  have hpt : ∀ d : Option (Finset I) → ℝ, (∀ k, lin (a k) d = 0) → d = 0 := by
    intro d hd
    have hs : ∀ J, d (some J) = 0 := fun J ↦ by
      have := hd (Sum.inl J); rw [hA1] at this; linarith
    have hn : d none = 0 := by
      have := hd (Sum.inr (Sum.inr (Sum.inl (Classical.arbitrary I))))
      rw [hA3] at this
      simp only [hs, ite_self, Finset.sum_const_zero, sub_zero] at this
      exact this
    funext j; cases j with
    | none => exact hn
    | some J => exact hs J
  -- feasible points give lotteries
  have hfeas : ∀ y, Feas a b y → ∃ l : Lottery 𝒞, ∀ i, y none ≤ l.cover i := by
    intro y hy
    refine ⟨{ weight := fun J ↦ y (some J)
              nonneg := fun J ↦ by have := hy (Sum.inl J); rw [hA1] at this; simp [b] at this; linarith
              total := by
                have h1 := hy (Sum.inr (Sum.inr (Sum.inr true)))
                have h2 := hy (Sum.inr (Sum.inr (Sum.inr false)))
                rw [hA4] at h1; rw [hA5] at h2
                simp [b] at h1 h2
                linarith
              support := fun J hJ ↦ by
                have h1 := hy (Sum.inr (Sum.inl J))
                have h2 := hy (Sum.inl J)
                rw [hA2, ite_eq_right_iff.mpr (fun h ↦ absurd h hJ)] at h1; rw [hA1] at h2
                simp [b] at h1 h2
                linarith }, fun i ↦ ?_⟩
    have := hy (Sum.inr (Sum.inr (Sum.inl i)))
    rw [hA3] at this
    simp only [b, Rat.cast_zero] at this
    simp only [Lottery.cover]
    linarith
  -- the optimum
  let x : Option (Finset I) → ℝ := fun j ↦
    match j with
    | none => coverValue 𝒞
    | some J => lot.weight J
  have hx : Feas a b x := by
    intro k
    rcases k with J | J | i | _ | _
    · rw [hA1]; simp [b, x, lot.nonneg J]
    · rw [hA2]; by_cases h : 𝒞 J
      · simp [b, h]
      · simp [b, x, h, lot.support J h]
    · rw [hA3]; simp only [b, x, Rat.cast_zero]
      have := hlot i; simp only [Lottery.cover] at this; linarith
    · rw [hA5]; simp [b, x, lot.total]
    · rw [hA4]; simp [b, x, lot.total]
  have hmax : ∀ y, Feas a b y → lin c y ≤ lin c x := by
    intro y hy
    obtain ⟨l, hl⟩ := hfeas y hy
    rw [hc, hc]
    exact le_coverValue l hl
  obtain ⟨q, hq⟩ := rat_value_of_isMax a b c hpt x hx hmax
  exact ⟨q, by rw [← hq, hc]⟩

/-- **`L` is rational** (Section 3.1). -/
theorem limitValue_rat {Ω : Type} [Fintype Ω] {S T : I → Type} [∀ i, Fintype (S i)]
    [∀ i, Fintype (T i)] (P : QIS.Information Ω (Profile S)) (Q : QIS.Information Ω (Profile T)) :
    ∃ q : ℚ, limitValue P Q = q := by
  obtain ⟨q, hq⟩ := coverValue_rat (Compatible P Q)
  exact ⟨1 - q, by simp [limitValue, hq]⟩

end Rational

section Fractional
variable {I : Type} [Fintype I] [DecidableEq I] {𝒞 : Finset I → Prop}

/-- Total weights of fractional covers of the players by members of `𝒞`. -/
def fracCovers (𝒞 : Finset I → Prop) : Set ℝ :=
  {s | ∃ y : Finset I → ℝ, (∀ J, 0 ≤ y J) ∧ (∀ J, ¬ 𝒞 J → y J = 0) ∧
    (∀ i, 1 ≤ ∑ J, if i ∈ J then y J else 0) ∧ ∑ J, y J = s}

/-- The fractional covering number of the player set by `𝒞`. -/
def fracCoverNumber (𝒞 : Finset I → Prop) : ℝ := sInf (fracCovers 𝒞)

/-- If every player belongs to some member of `𝒞`, then `β(𝒞) > 0`. -/
theorem coverValue_pos [Nonempty I] (h : ∀ i, ∃ J, 𝒞 J ∧ i ∈ J) : 0 < coverValue 𝒞 := by
  classical
  choose Jc hJc using h
  let P := univ.image Jc
  have hP : P.Nonempty := univ_nonempty.image _
  have hmem : ∀ J ∈ P, 𝒞 J := by
    intro J hJ
    obtain ⟨i, -, rfl⟩ := mem_image.mp hJ
    exact (hJc i).1
  have hpos : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  refine lt_of_lt_of_le (div_pos one_pos hpos) (le_coverValue (Lottery.uniform P hP hmem) ?_)
  intro i
  rw [Lottery.uniform_cover]
  apply div_le_div_of_nonneg_right _ hpos.le
  have : (P.filter (i ∈ ·)).Nonempty :=
    ⟨Jc i, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), (hJc i).2⟩⟩
  exact_mod_cast this.card_pos

/-- **Fractional covering number.** If every player belongs to some member of `𝒞` (e.g. when every
singleton is in `𝒞`), the fractional covering number is `1 / β(𝒞)`, and it is attained. -/
theorem fracCoverNumber_eq [Nonempty I] (h : ∀ i, ∃ J, 𝒞 J ∧ i ∈ J) :
    fracCoverNumber 𝒞 = 1 / coverValue 𝒞 ∧ 1 / coverValue 𝒞 ∈ fracCovers 𝒞 := by
  have hβ := coverValue_pos h
  obtain ⟨J₀, hJ₀, -⟩ := h (Classical.arbitrary I)
  obtain ⟨lot, hlot⟩ := exists_optimal_lottery hJ₀
  set β := coverValue 𝒞
  have hmem : 1 / β ∈ fracCovers 𝒞 := by
    refine ⟨fun J ↦ lot.weight J / β, fun J ↦ div_nonneg (lot.nonneg J) hβ.le,
      fun J hJ ↦ by simp [lot.support J hJ], fun i ↦ ?_, ?_⟩
    · have : (∑ J, if i ∈ J then lot.weight J / β else 0) = lot.cover i / β := by
        simp only [Lottery.cover, Finset.sum_div]
        exact Finset.sum_congr rfl fun J _ ↦ by split_ifs <;> simp
      rw [this, le_div_iff₀ hβ, one_mul]
      exact hlot i
    · rw [← Finset.sum_div, lot.total]
  refine ⟨le_antisymm (csInf_le ⟨0, ?_⟩ hmem) (le_csInf ⟨_, hmem⟩ ?_), hmem⟩
  · rintro s ⟨y, hy0, -, -, rfl⟩
    exact Finset.sum_nonneg fun J _ ↦ hy0 J
  · rintro s ⟨y, hy0, hys, hyc, rfl⟩
    set s := ∑ J, y J
    have hs1 : 1 ≤ s := by
      refine (hyc (Classical.arbitrary I)).trans (Finset.sum_le_sum fun J _ ↦ ?_)
      split_ifs
      · exact le_rfl
      · exact hy0 J
    have hs : 0 < s := by linarith
    let l : Lottery 𝒞 :=
      { weight := fun J ↦ y J / s
        nonneg := fun J ↦ div_nonneg (hy0 J) hs.le
        total := by rw [← Finset.sum_div, div_self hs.ne']
        support := fun J hJ ↦ by simp [hys J hJ] }
    have hle : 1 / s ≤ β := le_coverValue l fun i ↦ by
      have : l.cover i = (∑ J, if i ∈ J then y J else 0) / s := by
        simp only [Lottery.cover, l, Finset.sum_div]
        exact Finset.sum_congr rfl fun J _ ↦ by split_ifs <;> simp
      rw [this]
      exact div_le_div_of_nonneg_right (hyc i) hs.le
    rw [div_le_iff₀ hβ]
    rw [div_le_iff₀ hs] at hle
    linarith

/-- Equivalently, `β(𝒞) = 1 / fracCoverNumber 𝒞`. -/
theorem coverValue_eq_inv_fracCoverNumber [Nonempty I] (h : ∀ i, ∃ J, 𝒞 J ∧ i ∈ J) :
    coverValue 𝒞 = 1 / fracCoverNumber 𝒞 := by
  rw [(fracCoverNumber_eq h).1, one_div_one_div]

/-- In particular this holds whenever every singleton is in `𝒞`. -/
theorem fracCoverNumber_eq_of_singletons [Nonempty I] (h : ∀ i, 𝒞 {i}) :
    fracCoverNumber 𝒞 = 1 / coverValue 𝒞 :=
  (fracCoverNumber_eq fun i ↦ ⟨{i}, h i, mem_singleton_self i⟩).1

/-- The fractional covering number is rational. -/
theorem fracCoverNumber_rat (𝒞 : Finset I → Prop) [Nonempty I] (h : ∀ i, ∃ J, 𝒞 J ∧ i ∈ J) :
    ∃ q : ℚ, fracCoverNumber 𝒞 = q := by
  obtain ⟨q, hq⟩ := coverValue_rat 𝒞
  exact ⟨1 / q, by rw [(fracCoverNumber_eq h).1, hq]; push_cast; rfl⟩

end Fractional

section Graph
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The fractional chromatic number `χ_f(G)` of a finite simple graph: the fractional covering
number of its vertex set by independent sets. -/
def fracChromaticNumber (G : SimpleGraph V) : ℝ :=
  fracCoverNumber (fun J : Finset V ↦ G.IsIndepSet (J : Set V))

theorem indep_singleton (G : SimpleGraph V) (v : V) :
    G.IsIndepSet (({v} : Finset V) : Set V) := by
  simp [SimpleGraph.IsIndepSet]

/-- `β(independent sets of G) = 1 / χ_f(G)`. -/
theorem coverValue_indep [Nonempty V] (G : SimpleGraph V) :
    coverValue (fun J : Finset V ↦ G.IsIndepSet (J : Set V)) = 1 / fracChromaticNumber G :=
  coverValue_eq_inv_fracCoverNumber fun v ↦ ⟨{v}, indep_singleton G v, mem_singleton_self v⟩

/-- **Proposition 4.5, combinatorial part.** If the compatible groups are exactly the independent
sets of a graph `G` on the players, then `L = 1 - 1 / χ_f(G)`. -/
theorem limitValue_eq_of_graph {Ω : Type} [Fintype Ω] {S T : V → Type} [∀ i, Fintype (S i)]
    [∀ i, Fintype (T i)] [Nonempty V] (P : QIS.Information Ω (Profile S))
    (Q : QIS.Information Ω (Profile T)) (G : SimpleGraph V)
    (hG : ∀ J : Finset V, Compatible P Q J ↔ G.IsIndepSet (J : Set V)) :
    limitValue P Q = 1 - 1 / fracChromaticNumber G := by
  have : Compatible P Q = fun J : Finset V ↦ G.IsIndepSet (J : Set V) :=
    funext fun J ↦ propext (hG J)
  rw [limitValue, this, coverValue_indep]

/-- `χ_f` of the five-cycle (as the family `fiveCycleIndep`) is `5/2`. -/
theorem fracCoverNumber_fiveCycle : fracCoverNumber fiveCycleIndep = 5 / 2 := by
  have hs : ∀ i : Fin 5, fiveCycleIndep {i} := by
    intro i a ha b hb
    rw [mem_singleton] at ha hb
    rw [ha, hb]
    clear ha hb a b
    revert i; decide
  rw [fracCoverNumber_eq_of_singletons hs, coverValue_fiveCycle]
  norm_num

end Graph

end PrivateForecast
end
