module

public import PrivateForecast.Limit

/-!
# Corollaries 3.3 and 4.4

* `compatible_mono`: compatibility families are downward closed.
* Corollary 3.3: with two players the limit is `0`, `1/2` or `1`.
* Corollary 4.4: if every group of at most `k` of the `m` players is compatible, then
  `R_n ≤ 1 - k/m` for every `n`; if the compatible groups are exactly the groups of size at most
  `k` (the family `𝒟_k`), then `R_n → 1 - k/m`.
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

section Cor
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

/-- Compatibility families are downward closed. -/
theorem compatible_mono {J K : Finset I} (hKJ : K ⊆ J) (h : Compatible P Q J) :
    Compatible P Q K := by
  obtain ⟨C, g, hg⟩ := h
  exact ⟨C, g, fun i hi ↦ hg i (hKJ hi)⟩

/-- **Corollary 3.3 (a).** Two players compatible together: `R_n → 0`. -/
theorem two_player_limit_zero [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (hprior : P.prior = Q.prior) (hu : Compatible P Q univ) :
    Tendsto (marketCost P Q) atTop (𝓝 0) := by
  have hL : limitValue P Q = 0 := by
    unfold limitValue; rw [coverValue_eq_one_of_univ hu]; ring
  simpa [hL] using tendsto_marketCost P Q hprior

/-- **Corollary 3.3 (b).** Two players, each compatible alone but not together: `R_n → 1/2`. -/
theorem two_player_limit_half [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (hI : Fintype.card I = 2) (hprior : P.prior = Q.prior) (hs : ∀ i, Compatible P Q {i})
    (hu : ¬ Compatible P Q univ) :
    Tendsto (marketCost P Q) atTop (𝓝 (1 / 2)) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hL : limitValue P Q = 1 / 2 := by
    unfold limitValue; rw [coverValue_eq_half_of_card_two hI hs hu]; ring
  simpa [hL] using tendsto_marketCost P Q hprior

/-- **Corollary 3.3 (c).** Some player not compatible alone: `R_n → 1`. -/
theorem two_player_limit_one [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (hprior : P.prior = Q.prior) {i : I} (hi : ¬ Compatible P Q {i}) :
    Tendsto (marketCost P Q) atTop (𝓝 1) := by
  have hL : limitValue P Q = 1 := by
    unfold limitValue
    rw [coverValue_eq_zero_of_uncovered (i := i) fun J hJ hiJ ↦
      hi (compatible_mono P Q (singleton_subset_iff.mpr hiJ) hJ)]
    ring
  simpa [hL] using tendsto_marketCost P Q hprior

/-- **Corollary 3.3.** With two players the limit is `0`, `1/2` or `1`, according to whether
the pair is compatible, each player but not the pair is compatible, or some player is not
compatible alone. -/
theorem two_player_trichotomy [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (hI : Fintype.card I = 2) (hprior : P.prior = Q.prior) :
    (Compatible P Q univ ∧ Tendsto (marketCost P Q) atTop (𝓝 0)) ∨
      ((∀ i, Compatible P Q {i}) ∧ ¬ Compatible P Q univ ∧
        Tendsto (marketCost P Q) atTop (𝓝 (1 / 2))) ∨
      ((∃ i, ¬ Compatible P Q {i}) ∧ Tendsto (marketCost P Q) atTop (𝓝 1)) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  by_cases hu : Compatible P Q univ
  · exact Or.inl ⟨hu, two_player_limit_zero P Q hprior hu⟩
  by_cases hs : ∀ i, Compatible P Q {i}
  · exact Or.inr (Or.inl ⟨hs, hu, two_player_limit_half P Q hI hprior hs hu⟩)
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  exact Or.inr (Or.inr ⟨⟨i, hi⟩, two_player_limit_one P Q hprior hi⟩)

/-- **Corollary 4.4 (b), bound.** If every single player is compatible then
`L ≤ 1 - 1/m`. -/
theorem limitValue_le_of_singletons [Nonempty I] (hs : ∀ i, Compatible P Q {i}) :
    limitValue P Q ≤ 1 - 1 / (Fintype.card I : ℝ) :=
  one_sub_coverValue_le hs

/-- **Corollary 4.4 (c).** If every group of at most `k ≤ m` players is compatible, then
`L ≤ 1 - k/m` and `R_n ≤ 1 - k/m` for every `n`. -/
theorem marketCost_le_of_groups [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (hprior : P.prior = Q.prior) {k : ℕ} (hk : k ≤ Fintype.card I)
    (hc : ∀ J : Finset I, J.card ≤ k → Compatible P Q J) :
    limitValue P Q ≤ 1 - (k : ℝ) / Fintype.card I ∧
      ∀ n, marketCost P Q n ≤ 1 - (k : ℝ) / Fintype.card I := by
  have hβ : (k : ℝ) / Fintype.card I ≤ coverValue (Compatible P Q) := by
    rw [← coverValue_card_le hk]; exact coverValue_mono hc
  have hL : limitValue P Q ≤ 1 - (k : ℝ) / Fintype.card I := by unfold limitValue; linarith
  refine ⟨hL, fun n ↦ (marketCost_le P Q hprior n).trans ?_⟩
  have h0 : 0 ≤ 1 / (maxCard T : ℝ) ^ n := by positivity
  have h1 := limitValue_nonneg P Q
  nlinarith

/-- **Corollary 4.4 (a).** If the compatible groups are exactly the groups of at most `k ≤ m`
players (the family `𝒟_k`), then `L = 1 - k/m` and `R_n → 1 - k/m`. -/
theorem limit_of_family_D [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (hprior : P.prior = Q.prior) {k : ℕ} (hk : k ≤ Fintype.card I)
    (hc : ∀ J : Finset I, Compatible P Q J ↔ J.card ≤ k) :
    limitValue P Q = 1 - (k : ℝ) / Fintype.card I ∧
      Tendsto (marketCost P Q) atTop (𝓝 (1 - (k : ℝ) / Fintype.card I)) := by
  have hfam : Compatible P Q = fun J ↦ J.card ≤ k := funext fun J ↦ propext (hc J)
  have hL : limitValue P Q = 1 - (k : ℝ) / Fintype.card I := by
    unfold limitValue; rw [hfam, coverValue_card_le hk]
  exact ⟨hL, hL ▸ tendsto_marketCost P Q hprior⟩

end Cor
end PrivateForecast
end
