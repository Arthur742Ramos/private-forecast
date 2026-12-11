module

public import PrivateForecast.Sec23Compat
public import PrivateForecast.Sec4Limits
public import PrivateForecast.Sec23Product

/-!
# The price of a common coupling, assembled

* `price_of_groups`: if every group of at most `k` players is compatible, then
  `R(μ, ν) ≤ (1 - k/m)(1 - 1/K)`.
* `price_of_garblings`: if every player's target experiment is a garbling of its source
  experiment, then `R(μ, ν) ≤ (1 - 1/m)(1 - 1/K)`, and the bound is `< 1 - 1/m` when `m ≥ 2`.
  (With one player the bound is `0 = 1 - 1/m`, so the strict inequality needs `m ≥ 2`.)
* `price_sharp`: for every `m ≥ 2`, `1 ≤ k < m` and `ε > 0`, there are full-support structures
  on `m` players with the same joint law of the state and any `k` players' signals, and
  `R(μ, ν) > 1 - k/m - ε`. The structures are blocks `μ^{⊗n}, ν^{⊗n}` of the realization
  examples; `margAt_power` shows that blocks preserve equal group marginals.
-/

@[expose] public section

open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

section Price
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω] [DecidableEq Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

omit [Nonempty I] [∀ i, Nonempty (S i)] in
theorem one_le_maxCard [Nonempty I] : (1 : ℝ) ≤ maxCard T := by
  have h1 : 0 < Fintype.card (T (Classical.arbitrary I)) := Fintype.card_pos
  have h2 := Finset.le_sup (f := fun i ↦ Fintype.card (T i)) (mem_univ (Classical.arbitrary I))
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega)).trans h2

/-- **Price of a common coupling (a), groups.** -/
theorem price_of_groups (hprior : P.prior = Q.prior) {k : ℕ} (hk : k ≤ Fintype.card I)
    (hc : ∀ J : Finset I, J.card ≤ k → Compatible P Q J) :
    cost P Q ≤ (1 - (k : ℝ) / Fintype.card I) * (1 - 1 / (maxCard T : ℝ)) := by
  have hL := (marketCost_le_of_groups P Q hprior hk hc).1
  have h1 := marketCost_le P Q hprior 1
  rw [marketCost_one P Q hprior, pow_one] at h1
  have hK := one_le_maxCard (T := T)
  have h0 : 0 ≤ 1 - 1 / (maxCard T : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hK
  exact h1.trans (mul_le_mul_of_nonneg_right hL h0)

/-- **Price of a common coupling (a), garblings.** If every player's target experiment is a
garbling of its source experiment, then `R(μ, ν) ≤ (1 - 1/m)(1 - 1/K)`, and this is
`< 1 - 1/m` when there are at least two players. -/
theorem price_of_garblings (hprior : P.prior = Q.prior) (hg : ∀ i, IsGarbling P Q i) :
    cost P Q ≤ (1 - 1 / (Fintype.card I : ℝ)) * (1 - 1 / (maxCard T : ℝ)) ∧
      (2 ≤ Fintype.card I →
        (1 - 1 / (Fintype.card I : ℝ)) * (1 - 1 / (maxCard T : ℝ)) <
          1 - 1 / (Fintype.card I : ℝ)) := by
  have hc : ∀ J : Finset I, J.card ≤ 1 → Compatible P Q J := by
    intro J hJ
    rcases Finset.card_le_one_iff_subset_singleton.mp hJ with ⟨i, hi⟩
    rcases Finset.subset_singleton_iff.mp hi with rfl | rfl
    · exact compatible_empty P Q hprior
    · exact (compatible_singleton_iff P Q i).2 (hg i)
  have hm : 1 ≤ Fintype.card I := Fintype.card_pos
  refine ⟨by exact_mod_cast price_of_groups P Q hprior hm hc, fun h2 ↦ ?_⟩
  have hm2 : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast h2
  have hpos : 0 < 1 - 1 / (Fintype.card I : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hK := one_le_maxCard (T := T)
  have : 0 < 1 / (maxCard T : ℝ) := by positivity
  nlinarith

end Price

/-! ### Blocks preserve equal group marginals -/

section Blocks
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S : I → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

theorem sum_market_prod {n : ℕ} (f : Fin n → Profile S → ℝ) :
    ∑ s : Profile (fun i ↦ Fin n → S i), ∏ k, f k (market s k) = ∏ k, ∑ u, f k u := by
  exact (Fintype.sum_equiv (marketEquiv S n) _ (fun s ↦ ∏ k, f k (s k)) (fun _ ↦ rfl)).trans
    (Fintype.prod_sum f).symm

theorem margAt_eq_sum (P : Information Ω (Profile S)) (J : Finset I) (ω : Ω) (s : Profile S) :
    margAt P J ω s = ∑ t, if ∀ i ∈ J, t i = s i then P.weight ω t else 0 := by
  unfold margAt
  rw [sum_filter]

/-- The group marginals of a block are products of the group marginals of its markets. -/
theorem margAt_power (P : Information Ω (Profile S)) (n : ℕ) (J : Finset I) (θ : Fin n → Ω)
    (s : Profile (fun i ↦ Fin n → S i)) :
    margAt (power P n) J θ s = ∏ k, margAt P J (θ k) (market s k) := by
  rw [margAt_eq_sum]
  simp only [margAt_eq_sum]
  rw [← sum_market_prod]
  refine sum_congr rfl fun t _ ↦ ?_
  have hcond : (∀ i ∈ J, t i = s i) ↔ ∀ k, ∀ i ∈ J, market t k i = market s k i := by
    constructor
    · intro h k i hi; exact congrFun (h i hi) k
    · intro h i hi; funext k; exact h k i hi
  simp only [power]
  rw [show (∏ k, if ∀ i ∈ J, market t k i = market s k i then P.weight (θ k) (market t k) else 0)
      = ∏ k, (P.weight (θ k) (market t k) *
          if ∀ i ∈ J, market t k i = market s k i then 1 else 0) from
      prod_congr rfl fun k _ ↦ by split_ifs <;> simp,
    prod_mul_distrib, prod_boole]
  by_cases h : ∀ i ∈ J, t i = s i
  · rw [if_pos h, if_pos (by simpa using hcond.1 h), mul_one]
  · rw [if_neg h, if_neg (by simpa using fun h' ↦ h (hcond.2 h')), mul_zero]

theorem power_weight_pos {P : Information Ω (Profile S)} (hpos : ∀ ω s, 0 < P.weight ω s) (n : ℕ)
    (θ : Fin n → Ω) (s : Profile (fun i ↦ Fin n → S i)) : 0 < (power P n).weight θ s := by
  show 0 < ∏ k, P.weight (θ k) (market s k)
  exact prod_pos fun k _ ↦ hpos _ _

end Blocks

/-- **Price of a common coupling (b).** For every `m ≥ 2`, every `1 ≤ k < m` and every
`ε > 0`, there are full-support structures on `m` players in which the joint law of the state
and the signals of every `k` players is the same, and `R(μ, ν) > 1 - k/m - ε`. -/
theorem price_sharp {m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ P Q : Information (Fin n → Bool) (Profile fun _ : Fin m ↦ Fin n → Bool),
      (∀ θ s, 0 < P.weight θ s) ∧ (∀ θ t, 0 < Q.weight θ t) ∧
      (∀ J : Finset (Fin m), J.card ≤ k → ∀ θ s, margAt P J θ s = margAt Q J θ s) ∧
      1 - (k : ℝ) / m - ε < cost P Q := by
  have _hk1 := hk1
  have _hkm := hkm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨e, he0, he, -⟩ := Realization.exists_eps (m := m) (3 / 4) (by norm_num)
    (Realization.familyD (m := m) k) one_pos
  have h := Realization.sharp_D hm1 hkm.le (3 / 4) (by norm_num) (by norm_num) e he0 he
  obtain ⟨hP, hQ, hmarg, -, -, -, hlim⟩ := h
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (show 1 - (k : ℝ) / m - ε < 1 - (k : ℝ) / m by
    linarith))).exists
  refine ⟨n, _, _, power_weight_pos hP n, power_weight_pos hQ n, fun J hJ θ s ↦ ?_, hn⟩
  rw [margAt_power, margAt_power]
  exact prod_congr rfl fun j _ ↦ hmarg J hJ _ _

end PrivateForecast
end
