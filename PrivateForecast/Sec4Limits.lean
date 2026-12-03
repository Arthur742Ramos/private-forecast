module

public import PrivateForecast.Sec4Realization
public import PrivateForecast.Corollaries

/-!
# Corollary 4.4: possible limits and audits (realization parts)

* `limits_rat` (**(a)**): every rational `r ∈ [0, 1]` is the limit `L(μ, ν)` (and the limit of
  `R_n`) for some pair of finite structures; `limitValue_mem_Icc`: every limit lies in `[0, 1]`.
* `limitValue_le_of_same_experiments` (**(b)**, bound): if every player's own state–signal
  experiment is the same under `μ` and `ν`, then `L ≤ 1 - 1/m`.
* `limits_rat_binary` (**(b)**, realization): every rational `r ∈ [0, 1)` is attained by
  full-support binary forecasting structures with accuracy `α`, at total-variation distance at
  most any given `δ > 0`.
* `sharp_D` (**(c)**, sharpness): for `𝒟_k` the bound `1 - k/m` is the limit, although every
  group of at most `k` players has an unchanged joint law and both structures have full support.
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

namespace Realization

/-- The family `𝒟_k = {J : |J| ≤ k}`. -/
def familyD {m : ℕ} (k : ℕ) (J : Finset (Fin m)) : Prop := J.card ≤ k

instance {m k : ℕ} : DecidablePred (familyD (m := m) k) := fun J ↦
  inferInstanceAs (Decidable (J.card ≤ k))

theorem familyD_down {m k : ℕ} : ∀ A B : Finset (Fin m), A ⊆ B → familyD k B → familyD k A :=
  fun _ _ h hB ↦ (card_le_card h).trans hB

theorem familyD_empty {m k : ℕ} : familyD (m := m) k ∅ := by simp [familyD]

/-- **Corollary 4.4 (c), sharpness.** For `𝒟_k` on `m ≥ 1` players, the realized pair has full
support, every group of at most `k` players has the same joint law of state and signals under
`μ` and `ν_ε`, `R_n ≤ 1 - k/m` for every `n`, and `L = lim R_n = 1 - k/m`. -/
theorem sharp_D {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1)
    (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (1 - α) ^ m / max 1 ((minimalOut (familyD (m := m) k)).card : ℝ)) :
    let P := source (m := m) α hα hα1
    let Q := target α hα hα1 (familyD k) familyD_empty ε hε0 hε
    (∀ θ s, 0 < P.weight θ s) ∧ (∀ θ t, 0 < Q.weight θ t) ∧
    (∀ J : Finset (Fin m), J.card ≤ k → ∀ θ s, margAt P J θ s = margAt Q J θ s) ∧
    (∀ J, Compatible P Q J ↔ J.card ≤ k) ∧
    (∀ n, marketCost P Q n ≤ 1 - (k : ℝ) / m) ∧
    limitValue P Q = 1 - (k : ℝ) / m ∧
    Tendsto (marketCost P Q) atTop (𝓝 (1 - (k : ℝ) / m)) := by
  intro P Q
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hR := realization α hα hα1 (familyD k) familyD_empty ε hε0 hε familyD_down
  have hc : ∀ J, Compatible P Q J ↔ J.card ≤ k := fun J ↦
    compatible_target_iff α hα hα1 (familyD k) familyD_empty ε hε0 hε familyD_down J
  have hprior : P.prior = Q.prior :=
    source_prior_eq_target_prior α hα hα1 (familyD k) familyD_empty ε hε0 hε
  have hk' : k ≤ Fintype.card (Fin m) := by simpa using hk
  have hlim := limit_of_family_D P Q hprior hk' hc
  have hup := marketCost_le_of_groups P Q hprior hk' fun J hJ ↦ (hc J).mpr hJ
  simp only [Fintype.card_fin] at hlim hup
  exact ⟨hR.1, hR.2.1, fun J hJ ↦ hR.2.2.2.1 J hJ, hc, hup.2, hlim.1, hlim.2⟩

/-- **Corollary 4.4 (a), realization.** Every rational `r ∈ [0, 1]` is the independent-market
limit of some pair of finite (binary-state, binary-signal, full-support) structures. -/
theorem limits_rat (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ P Q : Information Bool (Fin m → Bool),
      limitValue P Q = r ∧ Tendsto (marketCost P Q) atTop (𝓝 (r : ℝ)) := by
  obtain ⟨k, m, hm, hk, hr⟩ := rat_cast_eq_one_sub_div h0 h1
  obtain ⟨ε, hε0, hε, -⟩ := exists_eps (3 / 4) (by norm_num) (familyD (m := m) k) one_pos
  have h := sharp_D hm hk (3 / 4) (by norm_num) (by norm_num) ε hε0 hε
  exact ⟨m, hm, _, _, h.2.2.2.2.2.1.trans hr.symm, hr ▸ h.2.2.2.2.2.2⟩

/-- **Corollary 4.4 (b), realization.** For every accuracy `α ∈ (1/2, 1)`, every rational
`r ∈ [0, 1)` and every `δ > 0`, there are full-support binary forecasting structures with
accuracy `α` (hence unchanged marginals) at total-variation distance at most `δ` whose limit is
`r`. -/
theorem limits_rat_binary (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) (r : ℚ) (h0 : 0 ≤ r)
    (h1 : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ P Q : Information Bool (Fin m → Bool),
      BinaryForecast P α ∧ BinaryForecast Q α ∧
      (∀ θ s, 0 < P.weight θ s) ∧ (∀ θ t, 0 < Q.weight θ t) ∧
      tv (fun x : Bool × (Fin m → Bool) ↦ P.weight x.1 x.2) (fun x ↦ Q.weight x.1 x.2) ≤ δ ∧
      limitValue P Q = r ∧ Tendsto (marketCost P Q) atTop (𝓝 (r : ℝ)) := by
  obtain ⟨k, m, hm, hk, hr⟩ := rat_cast_eq_one_sub_div h0 h1.le
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have : (r : ℝ) = 1 := by simpa using hr
      exact absurd (by exact_mod_cast this : r = 1) h1.ne
    · exact hpos
  obtain ⟨ε, hε0, hε, htv⟩ := exists_eps α hα1 (familyD (m := m) k) hδ
  have h := sharp_D hm hk α hα hα1 ε hε0 hε
  have hR := realization α hα hα1 (familyD k) familyD_empty ε hε0 hε familyD_down
  refine ⟨m, hm, _, _, source_binaryForecast α hα hα1,
    hR.2.2.2.2.2 fun i ↦ by simpa [familyD] using hk1, h.1, h.2.1, hR.2.2.1.trans htv,
    h.2.2.2.2.2.1.trans hr.symm, hr ▸ h.2.2.2.2.2.2⟩

end Realization

section Bound
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S : I → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- **Corollary 4.4 (b), bound.** If every player's own state–signal experiment is the same
under `μ` and `ν` (same signal alphabets), every singleton is compatible (by gluing) and
`L ≤ 1 - 1/m`. -/
theorem limitValue_le_of_same_experiments [Nonempty I] (P Q : Information Ω (Profile S))
    (h : ∀ i ω s, margAt P {i} ω s = margAt Q {i} ω s) :
    limitValue P Q ≤ 1 - 1 / (Fintype.card I : ℝ) :=
  one_sub_coverValue_le fun i ↦ compatible_singleton_of_margAt_eq P Q i (h i)

/-- **Corollary 4.4 (a).** Every limit lies in `[0, 1]`. -/
theorem limitValue_mem_Icc [Nonempty I] [DecidableEq Ω] {T : I → Type} [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) :
    0 ≤ limitValue P Q ∧ limitValue P Q ≤ 1 := by
  refine ⟨limitValue_nonneg P Q, ?_⟩
  unfold limitValue
  linarith [coverValue_nonneg (𝒞 := Compatible P Q)]

end Bound
end PrivateForecast
