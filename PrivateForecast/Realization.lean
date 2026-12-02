module

public import PrivateForecast.Defs

/-!
# Realization of compatibility families (Theorem 4.3)

Construction from the proof of Theorem 4.3 of *Private forecasts across independent markets*.

* Players are `I = Fin m`, states are `θ : Bool` with the uniform prior `(½, ½)`.
* `condLaw α θ x = P_θ(x) = ∏_i (if x i = θ then α else 1 - α)`: `m` conditionally
  independent binary forecasts of accuracy `α`.
* `walsh E x = χ_E(x) = ∏_{i ∈ E} (if x i then -1 else 1) = (-1)^{Σ_{i∈E} x_i}`.
* `bsign θ = (-1)^θ`, with the convention `bsign false = 1`, `bsign true = -1`.
* `minimalOut D = 𝓗`: the minimal subsets of `I` not in the family `𝒟 = D`.
* `perturbed α ε 𝓗 θ t = Q_θ(t) = P_θ(t) + ε (-1)^θ Σ_{E ∈ 𝓗} χ_E(t)`.
* `source α` is `μ(θ, s) = ½ P_θ(s)`, `target α D ε` is `ν_ε(θ, t) = ½ Q_θ(t)`, both as
  `QIS.Information Bool (Fin m → Bool)`.
* `marginal f J y = Σ_{t : t|_J = y|_J} f t` is the projection of `f` on the coordinates in
  `J`, evaluated at (the restriction to `J` of) `y`.

Main results: `target` is a well-defined information structure with full support and the same
prior as `source` (`source_prior`, `target_prior`, `source_pos`, `target_pos`); the TV bound
`tv_source_target_le`; the projected-law formula (4.1) `marginal_perturbed`; and its consequences
`marginal_target_eq_of_mem` (laws agree on groups in `𝒟`), `target_accuracy` (each player is
correct with probability `α`) and `marginal_target_ne_of_mem_minimalOut` (laws differ on every
`E ∈ 𝓗`).
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

namespace Realization

variable {m : ℕ}

/-- Probability of signal `b` in state `θ` for a forecast of accuracy `α`. -/
def acc (α : ℝ) (θ b : Bool) : ℝ := if b = θ then α else 1 - α

/-- `P_θ(x) = ∏_i (if x i = θ then α else 1 - α)` (Theorem 4.3). -/
def condLaw (α : ℝ) (θ : Bool) (x : Fin m → Bool) : ℝ := ∏ i, acc α θ (x i)

/-- The projected law `P_θ^J(y) = ∏_{i ∈ J} (if y i = θ then α else 1 - α)`. -/
def projLaw (α : ℝ) (J : Finset (Fin m)) (θ : Bool) (y : Fin m → Bool) : ℝ :=
  ∏ i ∈ J, acc α θ (y i)

/-- `(-1)^b`, with the convention `false ↦ 1`, `true ↦ -1`. -/
def bsign (b : Bool) : ℝ := if b then -1 else 1

/-- The Walsh character `χ_E(x) = (-1)^{Σ_{i ∈ E} x_i}`. -/
def walsh (E : Finset (Fin m)) (x : Fin m → Bool) : ℝ := ∏ i ∈ E, bsign (x i)

/-- The family `𝓗` of minimal subsets of `I` that are not in `𝒟` (Theorem 4.3). -/
def minimalOut (D : Finset (Fin m) → Prop) [DecidablePred D] : Finset (Finset (Fin m)) :=
  univ.filter fun E ↦ ¬ D E ∧ ∀ F, F ⊂ E → D F

/-- `Q_θ(t) = P_θ(t) + ε (-1)^θ Σ_{E ∈ 𝓗} χ_E(t)` (Theorem 4.3). -/
def perturbed (α ε : ℝ) (H : Finset (Finset (Fin m))) (θ : Bool) (t : Fin m → Bool) : ℝ :=
  condLaw α θ t + ε * bsign θ * ∑ E ∈ H, walsh E t

/-- The marginal on the coordinates in `J` of `f`, evaluated at `y|_J`:
`Σ_{t : ∀ i ∈ J, t i = y i} f t`. -/
def marginal (f : (Fin m → Bool) → ℝ) (J : Finset (Fin m)) (y : Fin m → Bool) : ℝ :=
  ∑ t ∈ univ.filter (fun t : Fin m → Bool ↦ ∀ i ∈ J, t i = y i), f t

theorem marginal_prod (g : Fin m → Bool → ℝ) (J : Finset (Fin m)) (y : Fin m → Bool) :
    marginal (fun t ↦ ∏ i, g i (t i)) J y = ∏ i, if i ∈ J then g i (y i) else ∑ b, g i b := by
  unfold marginal
  have h : univ.filter (fun t : Fin m → Bool ↦ ∀ i ∈ J, t i = y i) =
      Fintype.piFinset (fun i ↦ if i ∈ J then {y i} else univ) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i ↦ ?_
    split_ifs with hi <;> simp [hi]
  rw [h, ← Finset.prod_univ_sum]
  refine prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

theorem marginal_empty (f : (Fin m → Bool) → ℝ) (y : Fin m → Bool) :
    marginal f ∅ y = ∑ t, f t := by
  simp [marginal]

theorem acc_add (α : ℝ) (θ : Bool) : acc α θ true + acc α θ false = 1 := by
  cases θ <;> simp [acc]

theorem marginal_condLaw (α : ℝ) (θ : Bool) (J : Finset (Fin m)) (y : Fin m → Bool) :
    marginal (condLaw α θ) J y = projLaw α J θ y := by
  have := marginal_prod (fun _ b ↦ acc α θ b) J y
  simp only [Fintype.sum_bool, acc_add] at this
  rw [show condLaw α θ = fun t ↦ ∏ i, acc α θ (t i) from rfl, this, Finset.prod_ite_mem,
    univ_inter, projLaw]

theorem walsh_eq_prod (E : Finset (Fin m)) (x : Fin m → Bool) :
    walsh E x = ∏ i, if i ∈ E then bsign (x i) else 1 := by
  rw [Finset.prod_ite_mem, univ_inter, walsh]

/-- Summing `χ_E` over the coordinates outside `J` gives `0` unless `E ⊆ J`. -/
theorem marginal_walsh (E J : Finset (Fin m)) (y : Fin m → Bool) :
    marginal (walsh E) J y = if E ⊆ J then (2 : ℝ) ^ (m - J.card) * walsh E y else 0 := by
  have := marginal_prod (fun i b ↦ if i ∈ E then bsign b else 1) J y
  rw [show walsh E = fun t ↦ ∏ i, if i ∈ E then bsign (t i) else 1 from
    funext (walsh_eq_prod E), this]
  split_ifs with hEJ
  · have hfac : ∀ i, (if i ∈ J then (if i ∈ E then bsign (y i) else 1)
        else ∑ b, (if i ∈ E then bsign b else 1)) =
        (if i ∈ J then (if i ∈ E then bsign (y i) else 1) else 1) *
        (if i ∈ J then 1 else 2) := by
      intro i
      by_cases hi : i ∈ J
      · simp [hi]
      · have hiE : i ∉ E := fun h ↦ hi (hEJ h)
        simp [hi, hiE]
    rw [prod_congr rfl fun i _ ↦ hfac i, prod_mul_distrib, Finset.prod_ite_mem, univ_inter,
      mul_comm]
    congr 1
    · rw [prod_ite, prod_const_one, prod_const, one_mul]
      congr 1
      rw [show univ.filter (fun i ↦ ¬ i ∈ J) = Jᶜ by ext; simp, card_compl, Fintype.card_fin]
    · simp only [Finset.prod_ite_mem, univ_inter, inter_eq_right.mpr hEJ]
  · obtain ⟨i, hiE, hiJ⟩ := not_subset.mp hEJ
    refine prod_eq_zero (mem_univ i) ?_
    simp [hiE, hiJ, bsign]

/-- **Equation (4.1).** The marginal of `Q_θ` on the coordinates in `J` is
`P_θ^J(y) + ε (-1)^θ 2^{m - |J|} Σ_{E ∈ 𝓗, E ⊆ J} χ_E(y)`. -/
theorem marginal_perturbed (α ε : ℝ) (H : Finset (Finset (Fin m))) (θ : Bool)
    (J : Finset (Fin m)) (y : Fin m → Bool) :
    marginal (perturbed α ε H θ) J y =
      projLaw α J θ y + ε * bsign θ * (2 : ℝ) ^ (m - J.card) *
        ∑ E ∈ H.filter (· ⊆ J), walsh E y := by
  have h1 := marginal_condLaw α θ J y
  have h2 := fun E ↦ marginal_walsh E J y
  unfold marginal at h1 h2 ⊢
  simp only [perturbed, sum_add_distrib, ← mul_sum]
  rw [sum_comm, h1]
  simp only [h2, sum_filter, mul_sum]
  congr 1
  refine sum_congr rfl fun E _ ↦ ?_
  split_ifs <;> ring

theorem sum_condLaw (α : ℝ) (θ : Bool) : ∑ t : Fin m → Bool, condLaw α θ t = 1 := by
  rw [← marginal_empty _ (fun _ ↦ true), marginal_condLaw]
  simp [projLaw]

theorem sum_walsh {E : Finset (Fin m)} (hE : E.Nonempty) :
    ∑ t : Fin m → Bool, walsh E t = 0 := by
  rw [← marginal_empty _ (fun _ ↦ true), marginal_walsh]
  split_ifs with h
  · exact absurd (subset_empty.mp h) hE.ne_empty
  · rfl

theorem sum_perturbed (α ε : ℝ) {H : Finset (Finset (Fin m))} (hH : ∀ E ∈ H, E.Nonempty)
    (θ : Bool) : ∑ t : Fin m → Bool, perturbed α ε H θ t = 1 := by
  simp only [perturbed, sum_add_distrib, ← mul_sum, sum_condLaw]
  rw [sum_comm, sum_eq_zero fun E hE ↦ sum_walsh (hH E hE)]
  ring

theorem abs_walsh (E : Finset (Fin m)) (x : Fin m → Bool) : |walsh E x| = 1 := by
  rw [walsh, abs_prod]
  exact prod_eq_one fun i _ ↦ by unfold bsign; split_ifs <;> simp

theorem condLaw_ge (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) (θ : Bool) (x : Fin m → Bool) :
    (1 - α) ^ m ≤ condLaw α θ x := by
  have : (1 - α) ^ m = ∏ _i : Fin m, (1 - α) := by simp
  rw [this, condLaw]
  refine prod_le_prod₀ (fun _ _ ↦ by linarith) fun i _ ↦ ?_
  unfold acc; split_ifs <;> linarith

theorem condLaw_pos (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) (θ : Bool) (x : Fin m → Bool) :
    0 < condLaw α θ x :=
  lt_of_lt_of_le (pow_pos (by linarith) m) (condLaw_ge α hα hα1 θ x)

theorem abs_perturbation_le (ε : ℝ) (hε : 0 ≤ ε) (H : Finset (Finset (Fin m))) (θ : Bool)
    (t : Fin m → Bool) : |ε * bsign θ * ∑ E ∈ H, walsh E t| ≤ ε * H.card := by
  rw [abs_mul, abs_mul, abs_of_nonneg hε]
  have hs : |bsign θ| = 1 := by unfold bsign; split_ifs <;> simp
  rw [hs, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ hε
  calc |∑ E ∈ H, walsh E t| ≤ ∑ E ∈ H, |walsh E t| := abs_sum_le_sum_abs _ _
    _ = H.card := by simp [abs_walsh]

/-- Full support of `Q_θ`: `|ε Σ_E χ_E| ≤ ε |𝓗| < (1 - α)^m ≤ P_θ(t)`. -/
theorem perturbed_pos (α ε : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) (H : Finset (Finset (Fin m)))
    (hε0 : 0 < ε) (hε : ε < (1 - α) ^ m / max 1 (H.card : ℝ)) (θ : Bool) (t : Fin m → Bool) :
    0 < perturbed α ε H θ t := by
  have hmax : 0 < max 1 (H.card : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : ε * H.card < (1 - α) ^ m := by
    rw [lt_div_iff₀ hmax] at hε
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) hε0.le) hε
  have h2 := abs_perturbation_le ε hε0.le H θ t
  have h3 := condLaw_ge α hα hα1 θ t
  have h4 := neg_abs_le (ε * bsign θ * ∑ E ∈ H, walsh E t)
  unfold perturbed
  linarith

/-- Every member of `𝓗` is nonempty, because `∅ ∈ 𝒟`. -/
theorem nonempty_of_mem_minimalOut {D : Finset (Fin m) → Prop} [DecidablePred D] (h0 : D ∅)
    {E : Finset (Fin m)} (hE : E ∈ minimalOut D) : E.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  exact (mem_filter.mp hE).2.1 h0

/-- `𝓗` is an antichain. -/
theorem eq_of_subset_of_mem_minimalOut {D : Finset (Fin m) → Prop} [DecidablePred D]
    {E F : Finset (Fin m)} (hE : E ∈ minimalOut D) (hF : F ∈ minimalOut D) (hFE : F ⊆ E) :
    F = E := by
  by_contra hne
  exact (mem_filter.mp hF).2.1 ((mem_filter.mp hE).2.2 F (ssubset_of_subset_of_ne hFE hne))

/-- The source `μ(θ, s) = ½ P_θ(s)`. -/
def source (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) : Information Bool (Fin m → Bool) where
  weight θ s := condLaw α θ s / 2
  nonneg θ s := div_nonneg (condLaw_pos α hα hα1 θ s).le (by norm_num)
  total := by simp [← sum_div, sum_condLaw]

/-- **Theorem 4.3, item (1).** The target `ν_ε(θ, t) = ½ Q_θ(t)` is an information structure
(nonnegative, total mass one), for `0 < ε < (1 - α)^m / max(1, |𝓗|)`. -/
def target (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) (D : Finset (Fin m) → Prop)
    [DecidablePred D] (h0 : D ∅) (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ)) :
    Information Bool (Fin m → Bool) where
  weight θ t := perturbed α ε (minimalOut D) θ t / 2
  nonneg θ t := div_nonneg (perturbed_pos α ε hα hα1 _ hε0 hε θ t).le (by norm_num)
  total := by
    simp [← sum_div, sum_perturbed α ε (fun E hE ↦ nonempty_of_mem_minimalOut h0 hE)]

section Target
variable (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) (D : Finset (Fin m) → Prop)
    [DecidablePred D] (h0 : D ∅) (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε < (1 - α) ^ m / max 1 ((minimalOut D).card : ℝ))

theorem source_prior (θ : Bool) : (source (m := m) α hα hα1).prior θ = 1 / 2 := by
  simp [Information.prior, mass, source, ← sum_div, sum_condLaw]

theorem target_prior (θ : Bool) : (target α hα hα1 D h0 ε hε0 hε).prior θ = 1 / 2 := by
  simp [Information.prior, mass, target, ← sum_div,
    sum_perturbed α ε (fun E hE ↦ nonempty_of_mem_minimalOut h0 hE)]

/-- **Theorem 4.3, item (1).** Common prior `(½, ½)`. -/
theorem source_prior_eq_target_prior :
    (source (m := m) α hα hα1).prior = (target α hα hα1 D h0 ε hε0 hε).prior := by
  funext θ
  rw [source_prior, target_prior]

/-- **Theorem 4.3, item (2).** Full support of `μ`. -/
theorem source_pos (θ : Bool) (s : Fin m → Bool) : 0 < (source (m := m) α hα hα1).weight θ s :=
  div_pos (condLaw_pos α hα hα1 θ s) (by norm_num)

/-- **Theorem 4.3, item (2).** Full support of `ν_ε`. -/
theorem target_pos (θ : Bool) (t : Fin m → Bool) :
    0 < (target α hα hα1 D h0 ε hε0 hε).weight θ t :=
  div_pos (perturbed_pos α ε hα hα1 _ hε0 hε θ t) (by norm_num)

/-- **Theorem 4.3, item (3).** `TV(μ, ν_ε) ≤ 2^m |𝓗| ε / 2 = 2^{m-1} |𝓗| ε`. -/
theorem tv_source_target_le :
    tv (fun x : Bool × (Fin m → Bool) ↦ (source α hα hα1).weight x.1 x.2)
      (fun x ↦ (target α hα hα1 D h0 ε hε0 hε).weight x.1 x.2) ≤
      (2 : ℝ) ^ m / 2 * (minimalOut D).card * ε := by
  unfold tv
  rw [Fintype.sum_prod_type]
  have hpt : ∀ θ (t : Fin m → Bool),
      |(source α hα hα1).weight θ t - (target α hα hα1 D h0 ε hε0 hε).weight θ t| ≤
        ε * (minimalOut D).card / 2 := by
    intro θ t
    have h := abs_perturbation_le ε hε0.le (minimalOut D) θ t
    have : (source α hα hα1).weight θ t - (target α hα hα1 D h0 ε hε0 hε).weight θ t =
        -(ε * bsign θ * ∑ E ∈ minimalOut D, walsh E t) / 2 := by
      simp only [source, target, perturbed]; ring
    rw [this, abs_div, abs_neg, abs_two]
    linarith
  have hsum := sum_le_sum fun θ (_ : θ ∈ (univ : Finset Bool)) ↦
    sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin m → Bool))) ↦ hpt θ t
  simp only [sum_const, card_univ, Fintype.card_bool, Fintype.card_pi, Fintype.card_fin,
    prod_const, nsmul_eq_mul] at hsum
  push_cast at hsum
  have : (2 : ℝ) * (2 ^ m * (ε * (minimalOut D).card / 2)) / 2 =
      (2 : ℝ) ^ m / 2 * (minimalOut D).card * ε := by ring
  rw [← this]
  exact div_le_div_of_nonneg_right hsum (by norm_num)

/-- **Theorem 4.3, item (3)**, with the bound written as `2^{m-1} |𝓗| ε`. -/
theorem tv_source_target_le' :
    tv (fun x : Bool × (Fin m → Bool) ↦ (source α hα hα1).weight x.1 x.2)
      (fun x ↦ (target α hα hα1 D h0 ε hε0 hε).weight x.1 x.2) ≤
      (2 : ℝ) ^ (m - 1) * (minimalOut D).card * ε := by
  refine (tv_source_target_le α hα hα1 D h0 ε hε0 hε).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hε0.le
  rcases m with _ | k
  · norm_num
  · simp [pow_succ]

theorem marginal_div_two (f : (Fin m → Bool) → ℝ) (J : Finset (Fin m)) (y : Fin m → Bool) :
    marginal (fun t ↦ f t / 2) J y = marginal f J y / 2 := by
  simp [marginal, sum_div]

/-- The `(θ, s_J)` law under `μ`: `½ P_θ^J(y)`. -/
theorem marginal_source (θ : Bool) (J : Finset (Fin m)) (y : Fin m → Bool) :
    marginal ((source α hα hα1).weight θ) J y = projLaw α J θ y / 2 := by
  rw [show (source α hα hα1).weight θ = fun t ↦ condLaw α θ t / 2 from rfl, marginal_div_two,
    marginal_condLaw]

/-- **Equation (4.1)** for `ν_ε`: the `(θ, t_J)` law under `ν_ε` is
`½ (P_θ^J(y) + ε (-1)^θ 2^{m - |J|} Σ_{E ∈ 𝓗, E ⊆ J} χ_E(y))`. -/
theorem marginal_target (θ : Bool) (J : Finset (Fin m)) (y : Fin m → Bool) :
    marginal ((target α hα hα1 D h0 ε hε0 hε).weight θ) J y =
      (projLaw α J θ y + ε * bsign θ * (2 : ℝ) ^ (m - J.card) *
        ∑ E ∈ (minimalOut D).filter (· ⊆ J), walsh E y) / 2 := by
  rw [show (target α hα hα1 D h0 ε hε0 hε).weight θ =
    fun t ↦ perturbed α ε (minimalOut D) θ t / 2 from rfl, marginal_div_two, marginal_perturbed]

/-- **Theorem 4.3, item (5a).** If `𝒟` is downward closed and `J ∈ 𝒟`, the `(θ, t_J)` law
under `ν_ε` equals the `(θ, s_J)` law under `μ`: no member of `𝓗` is contained in `J`. -/
theorem marginal_target_eq_of_mem (hdown : ∀ A B, A ⊆ B → D B → D A) {J : Finset (Fin m)}
    (hJ : D J) (θ : Bool) (y : Fin m → Bool) :
    marginal ((target α hα hα1 D h0 ε hε0 hε).weight θ) J y =
      marginal ((source α hα hα1).weight θ) J y := by
  rw [marginal_target, marginal_source]
  have : (minimalOut D).filter (· ⊆ J) = ∅ := by
    refine filter_eq_empty_iff.mpr fun E hE hEJ ↦ ?_
    exact (mem_filter.mp hE).2.1 (hdown E J hEJ hJ)
  rw [this, sum_empty, mul_zero, add_zero]

/-- **Theorem 4.3, item (5b).** If `𝒟` is downward closed and contains every singleton, each
player's forecast under `ν_ε` is correct with probability exactly `α` in each state:
`ν_ε(θ, t_i = θ) = α / 2 = α · ν_ε(θ)`. -/
theorem target_accuracy (hdown : ∀ A B, A ⊆ B → D B → D A) (hsing : ∀ i, D {i})
    (i : Fin m) (θ : Bool) :
    ∑ t ∈ univ.filter (fun t : Fin m → Bool ↦ t i = θ),
        (target α hα hα1 D h0 ε hε0 hε).weight θ t = α / 2 := by
  have h := marginal_target_eq_of_mem α hα hα1 D h0 ε hε0 hε hdown (hsing i) θ (fun _ ↦ θ)
  rw [marginal_source] at h
  simpa [marginal, projLaw, acc] using h

/-- **Theorem 4.3, item (5b)**, conditional form: `ν_ε(t_i = θ | θ) = α`. -/
theorem target_accuracy_cond (hdown : ∀ A B, A ⊆ B → D B → D A) (hsing : ∀ i, D {i})
    (i : Fin m) (θ : Bool) :
    (∑ t ∈ univ.filter (fun t : Fin m → Bool ↦ t i = θ),
        (target α hα hα1 D h0 ε hε0 hε).weight θ t) /
      (target α hα hα1 D h0 ε hε0 hε).prior θ = α := by
  rw [target_accuracy α hα hα1 D h0 ε hε0 hε hdown hsing, target_prior]
  ring

/-- **Theorem 4.3, item (5c).** For `E ∈ 𝓗`, the `(θ, t_E)` law under `ν_ε` differs from the
`(θ, s_E)` law under `μ` by `½ ε (-1)^θ 2^{m - |E|} χ_E(y)` (since `𝓗` is an antichain). -/
theorem marginal_target_sub_source {E : Finset (Fin m)} (hE : E ∈ minimalOut D) (θ : Bool)
    (y : Fin m → Bool) :
    marginal ((target α hα hα1 D h0 ε hε0 hε).weight θ) E y -
        marginal ((source α hα hα1).weight θ) E y =
      ε * bsign θ * (2 : ℝ) ^ (m - E.card) * walsh E y / 2 := by
  rw [marginal_target, marginal_source]
  have : (minimalOut D).filter (· ⊆ E) = {E} := by
    ext F
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hF, hFE⟩
      exact eq_of_subset_of_mem_minimalOut hE hF hFE
    · rintro rfl
      exact ⟨hE, subset_refl _⟩
  rw [this, sum_singleton]
  ring

/-- **Theorem 4.3, item (5c).** For `E ∈ 𝓗` the `(θ, t_E)` law under `ν_ε` differs from the
`(θ, s_E)` law under `μ`, at every `θ` and every `y`. -/
theorem marginal_target_ne_of_mem_minimalOut {E : Finset (Fin m)} (hE : E ∈ minimalOut D)
    (θ : Bool) (y : Fin m → Bool) :
    marginal ((target α hα hα1 D h0 ε hε0 hε).weight θ) E y ≠
      marginal ((source α hα hα1).weight θ) E y := by
  intro h
  have h' := marginal_target_sub_source α hα hα1 D h0 ε hε0 hε hE θ y
  rw [h, sub_self] at h'
  have hw : walsh E y ≠ 0 := fun hw ↦ by simpa [hw] using abs_walsh E y
  have hs : bsign θ ≠ 0 := by unfold bsign; split_ifs <;> norm_num
  have : ε * bsign θ * (2 : ℝ) ^ (m - E.card) * walsh E y / 2 ≠ 0 := by
    have := hε0.ne'
    positivity
  exact this h'.symm

end Target

end Realization
end PrivateForecast
