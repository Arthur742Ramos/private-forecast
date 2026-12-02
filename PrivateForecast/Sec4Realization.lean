module

public import PrivateForecast.Sec4Rigidity
public import PrivateForecast.Realization

/-!
# Theorem 4.3: realization of compatibility families

With `Realization.source` (`μ`) and `Realization.target` (`ν_ε`):

* `compatible_target_iff`: `J ∈ 𝒞(μ, ν_ε) ↔ J ∈ 𝒟`, i.e. `𝒞(μ, ν_ε) = 𝒟`
  (`compatible_target_eq`), for every downward-closed `𝒟` containing `∅`.
* `source_binaryForecast`, `target_binaryForecast`: `μ` is a binary forecasting structure with
  accuracy `α`, and so is `ν_ε` when `𝒟` contains every singleton.
* `realization`: Theorem 4.3 bundled (full support, TV bound, unchanged `(θ, s_J)` laws on `𝒟`,
  `𝒞 = 𝒟`, binary forecasting structure).
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

namespace Realization

variable {m : ℕ}

theorem margAt_eq_marginal (P : Information Bool (Fin m → Bool)) (J : Finset (Fin m))
    (θ : Bool) (s : Fin m → Bool) : margAt P J θ s = marginal (P.weight θ) J s := by
  unfold margAt marginal
  congr

theorem sum_ite_eq_marginal (f : (Fin m → Bool) → ℝ) (i : Fin m) (θ : Bool) :
    ∑ t, (if t i = θ then f t else 0) = marginal f {i} (fun _ ↦ θ) := by
  rw [marginal, sum_filter]
  simp

/-- Every family not containing `J` has a minimal excluded subset of `J`. -/
theorem exists_minimalOut_subset {D : Finset (Fin m) → Prop} [DecidablePred D]
    {J : Finset (Fin m)} (hJ : ¬ D J) : ∃ E ∈ minimalOut D, E ⊆ J := by
  obtain ⟨E, hE, hmin⟩ := (univ.filter fun F : Finset (Fin m) ↦ F ⊆ J ∧ ¬ D F).exists_min_image
    card ⟨J, by simp [hJ]⟩
  simp only [mem_filter, mem_univ, true_and] at hE hmin
  refine ⟨E, ?_, hE.1⟩
  simp only [minimalOut, mem_filter, mem_univ, true_and]
  refine ⟨hE.2, fun F hF ↦ ?_⟩
  by_contra hDF
  have := hmin F ⟨hF.subset.trans hE.1, hDF⟩
  exact absurd (card_lt_card hF) (not_lt.mpr this)

section Thm
variable (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) (D : Finset (Fin m) → Prop)
    [DecidablePred D] (h0 : D ∅) (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ))

theorem source_playerAccuracy (i : Fin m) : PlayerAccuracy (source α hα hα1) i α := by
  intro θ
  rw [sum_ite_eq_marginal, marginal_source, source_prior]
  simp [projLaw, acc]
  ring

/-- **Theorem 4.3.** `μ` is a binary forecasting structure with accuracy `α`. -/
theorem source_binaryForecast : BinaryForecast (source (m := m) α hα hα1) α :=
  ⟨hα, hα1, source_prior α hα hα1, source_playerAccuracy α hα hα1⟩

theorem target_playerAccuracy (hdown : ∀ A B, A ⊆ B → D B → D A) {i : Fin m} (hi : D {i}) :
    PlayerAccuracy (target α hα hα1 D h0 ε hε0 hε) i α := by
  intro θ
  rw [sum_ite_eq_marginal, marginal_target_eq_of_mem α hα hα1 D h0 ε hε0 hε hdown hi,
    marginal_source, target_prior]
  simp [projLaw, acc]
  ring

/-- **Theorem 4.3, last statement.** If `𝒟` contains every singleton, `ν_ε` is a binary
forecasting structure with accuracy `α`. -/
theorem target_binaryForecast (hdown : ∀ A B, A ⊆ B → D B → D A) (hsing : ∀ i, D {i}) :
    BinaryForecast (target α hα hα1 D h0 ε hε0 hε) α :=
  ⟨hα, hα1, target_prior α hα hα1 D h0 ε hε0 hε,
    fun i ↦ target_playerAccuracy α hα hα1 D h0 ε hε0 hε hdown (hsing i)⟩

/-- For `{i} ∈ 𝓗`, the forecast `t_i` is correct with probability `α + 2^{m-1} ε` in each
state: `ν_ε(θ, t_i = θ) = (α + 2^{m-1} ε) / 2`. -/
theorem target_singleton_gain {i : Fin m} (hi : {i} ∈ minimalOut D) (θ : Bool) :
    ∑ t, (if t i = θ then (target α hα hα1 D h0 ε hε0 hε).weight θ t else 0) =
      (α + ε * 2 ^ (m - 1)) / 2 := by
  rw [sum_ite_eq_marginal]
  have h := marginal_target_sub_source α hα hα1 D h0 ε hε0 hε hi θ (fun _ ↦ θ)
  rw [marginal_source] at h
  have hb : bsign θ * bsign θ = 1 := by cases θ <;> simp [bsign]
  have hw : walsh {i} (fun _ ↦ θ) = bsign θ := by simp [walsh]
  rw [hw, card_singleton] at h
  have hp : projLaw α {i} θ (fun _ ↦ θ) = α := by simp [projLaw, acc]
  rw [hp] at h
  have : ε * bsign θ * 2 ^ (m - 1) * bsign θ / 2 = ε * 2 ^ (m - 1) / 2 := by
    rw [show ε * bsign θ * 2 ^ (m - 1) * bsign θ = ε * 2 ^ (m - 1) * (bsign θ * bsign θ) by
      ring, hb, mul_one]
  rw [this] at h
  linarith

/-- **Theorem 4.3, singleton case.** If `{i} ∈ 𝓗`, `t_i` is more accurate than `α`, and no
garbling of `s_i` (a guess of the state based on `s_i`) is correct with probability above `α`, so
`{i}` is not compatible. -/
theorem not_compatible_singleton {i : Fin m} (hi : {i} ∈ minimalOut D) :
    ¬ Compatible (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε) {i} := by
  rintro ⟨C, g, hg⟩
  have h := hg i (mem_singleton_self i)
  have hA := sum_obs_eq (source_playerAccuracy α hα hα1 i)
  have e : ∀ θ, (α + ε * 2 ^ (m - 1)) / 2 =
      g i true θ * ((if true = θ then α else 1 - α) * (1 / 2)) +
        g i false θ * ((if false = θ then α else 1 - α) * (1 / 2)) := by
    intro θ
    have := new_law_eq C (fun s ↦ s i) (fun t ↦ t i) (g i) h θ θ
    rw [target_singleton_gain α hα hα1 D h0 ε hε0 hε hi θ, Fintype.sum_bool, hA, hA,
      source_prior] at this
    exact this
  have e1 := e true
  have e2 := e false
  simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false] at e1 e2
  have s1 := law_bool_sum (g i true)
  have s2 := law_bool_sum (g i false)
  have n1 := (g i true).nonneg true
  have n2 := (g i true).nonneg false
  have n3 := (g i false).nonneg true
  have n4 := (g i false).nonneg false
  have hpow : 0 < ε * 2 ^ (m - 1) := by positivity
  have hu : (2 * α - 1) * (g i true true + g i false false) ≤ (2 * α - 1) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- **Theorem 4.3.** `𝒞(μ, ν_ε) = 𝒟`: a group is compatible iff it belongs to `𝒟`. -/
theorem compatible_target_iff (hdown : ∀ A B, A ⊆ B → D B → D A) (J : Finset (Fin m)) :
    Compatible (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε) J ↔ D J := by
  constructor
  · intro hc
    by_contra hJ
    obtain ⟨E, hE, hEJ⟩ := exists_minimalOut_subset hJ
    obtain ⟨C, g, hg⟩ := hc
    have hcE : Compatible (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε) E :=
      ⟨C, g, fun i hi ↦ hg i (hEJ hi)⟩
    have hne := nonempty_of_mem_minimalOut h0 hE
    by_cases h1 : E.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      exact not_compatible_singleton α hα hα1 D h0 ε hε0 hε hE hcE
    · have hsing : ∀ i ∈ E, D {i} := by
        intro i hi
        refine (mem_filter.mp hE).2.2 {i} (ssubset_of_subset_of_ne
          (singleton_subset_iff.mpr hi) ?_)
        intro heq
        exact h1 (heq ▸ card_singleton i)
      have heq := margAt_eq_of_compatible (ne_of_gt hα)
        (fun i _ ↦ source_playerAccuracy α hα hα1 i)
        (fun i hi ↦ target_playerAccuracy α hα hα1 D h0 ε hε0 hε hdown (hsing i hi))
        (fun θ ↦ by rw [source_prior]; norm_num) hcE true (fun _ ↦ true)
      rw [margAt_eq_marginal, margAt_eq_marginal] at heq
      exact marginal_target_ne_of_mem_minimalOut α hα hα1 D h0 ε hε0 hε hE true
        (fun _ ↦ true) heq.symm
  · intro hJ
    refine compatible_of_margAt_eq _ _ J fun θ s ↦ ?_
    rw [margAt_eq_marginal, margAt_eq_marginal]
    exact (marginal_target_eq_of_mem α hα hα1 D h0 ε hε0 hε hdown hJ θ s).symm

/-- **Theorem 4.3.** `𝒞(μ, ν_ε) = 𝒟`. -/
theorem compatible_target_eq (hdown : ∀ A B, A ⊆ B → D B → D A) :
    Compatible (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε) = D :=
  funext fun J ↦ propext (compatible_target_iff α hα hα1 D h0 ε hε0 hε hdown J)

/-- The limit of the realized pair: `L(μ, ν_ε) = 1 - β(𝒟)`. -/
theorem limitValue_target (hdown : ∀ A B, A ⊆ B → D B → D A) :
    limitValue (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε) = 1 - coverValue D := by
  unfold limitValue
  rw [compatible_target_eq α hα hα1 D h0 ε hε0 hε hdown]

/-- **Theorem 4.3 (bundled).** `ν_ε` has full support (as does `μ`); `TV(μ, ν_ε) ≤ 2^{m-1}|𝓗|ε`;
for every `J ∈ 𝒟` the laws of `(θ, s_J)` and `(θ, t_J)` coincide; `𝒞(μ, ν_ε) = 𝒟`; and if `𝒟`
contains every singleton, `ν_ε` is a binary forecasting structure with accuracy `α`. -/
theorem realization (hdown : ∀ A B, A ⊆ B → D B → D A) :
    (∀ θ t, 0 < (source (m := m) α hα hα1).weight θ t) ∧
    (∀ θ t, 0 < (target α hα hα1 D h0 ε hε0 hε).weight θ t) ∧
    tv (fun x : Bool × (Fin m → Bool) ↦ (source α hα hα1).weight x.1 x.2)
      (fun x ↦ (target α hα hα1 D h0 ε hε0 hε).weight x.1 x.2) ≤
      (2 : ℝ) ^ (m - 1) * (minimalOut D).card * ε ∧
    (∀ J, D J → ∀ θ s, margAt (source α hα hα1) J θ s =
      margAt (target α hα hα1 D h0 ε hε0 hε) J θ s) ∧
    Compatible (source α hα hα1) (target α hα hα1 D h0 ε hε0 hε) = D ∧
    ((∀ i, D {i}) → BinaryForecast (target α hα hα1 D h0 ε hε0 hε) α) :=
  ⟨source_pos α hα hα1, target_pos α hα hα1 D h0 ε hε0 hε,
    tv_source_target_le' α hα hα1 D h0 ε hε0 hε,
    fun _ hJ θ s ↦ by
      rw [margAt_eq_marginal, margAt_eq_marginal]
      exact (marginal_target_eq_of_mem α hα hα1 D h0 ε hε0 hε hdown hJ θ s).symm,
    compatible_target_eq α hα hα1 D h0 ε hε0 hε hdown,
    target_binaryForecast α hα hα1 D h0 ε hε0 hε hdown⟩

end Thm

/-! ### An admissible perturbation size -/

/-- A choice of `ε` with `0 < ε < (1 - α)^m / max(1, |𝓗|)` and `2^{m-1}|𝓗|ε ≤ δ`. -/
theorem exists_eps (α : ℝ) (hα1 : α < 1) (D : Finset (Fin m) → Prop) [DecidablePred D]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ) ∧
      (2 : ℝ) ^ (m - 1) * (minimalOut D).card * ε ≤ δ := by
  set b := (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ)
  set c := (2 : ℝ) ^ (m - 1) * (minimalOut D).card
  have hb : 0 < b := div_pos (pow_pos (by linarith) m)
    (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hc : 0 ≤ c := by positivity
  refine ⟨min (b / 2) (δ / (c + 1)), lt_min (by linarith) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  calc c * min (b / 2) (δ / (c + 1)) ≤ c * (δ / (c + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hc
    _ ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith

end Realization
end PrivateForecast
