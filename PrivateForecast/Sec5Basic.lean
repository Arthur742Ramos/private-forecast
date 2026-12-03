module

public import PrivateForecast.Limit
public import PrivateForecast.Contracts

/-!
# Section 5: common tools

* `sum_power_reindex`, `power_tail_lower`, `power_tail_upper`: Hoeffding bounds for empirical
  averages of a `[0,1]`-valued market statistic under `μ^{⊗n}`.
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

namespace Sec5

section Reindex
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] {S : I → Type}
  [∀ i, Fintype (S i)]

theorem sum_power_reindex (P : Information Ω (Profile S)) (n : ℕ)
    (F : (Fin n → Ω × Profile S) → ℝ) :
    ∑ θ, ∑ s, (power P n).weight θ s * F (fun k ↦ (θ k, market s k)) =
      ∑ x : Fin n → Ω × Profile S, (∏ k, P.weight (x k).1 (x k).2) * F x := by
  have h1 : ∀ θ : Fin n → Ω, ∑ s : Profile (fun i ↦ Fin n → S i),
      (power P n).weight θ s * F (fun k ↦ (θ k, market s k)) =
      ∑ s : Fin n → Profile S, (∏ k, P.weight (θ k) (s k)) * F (fun k ↦ (θ k, s k)) := fun θ ↦
    Fintype.sum_equiv (marketEquiv S n) _ _ (fun _ ↦ rfl)
  simp_rw [h1, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (pairEquiv Ω (Profile S) n) _ _ (fun _ ↦ rfl)

/-- Mean of a market statistic under one market of `P`. -/
def mean (P : Information Ω (Profile S)) (f : Ω × Profile S → ℝ) : ℝ :=
  ∑ ω, ∑ x, P.weight ω x * f (ω, x)

theorem mean_eq (P : Information Ω (Profile S)) (f : Ω × Profile S → ℝ) :
    ∑ y : Ω × Profile S, P.weight y.1 y.2 * f y = mean P f := by
  rw [Fintype.sum_prod_type]; rfl

theorem weight_total (P : Information Ω (Profile S)) :
    ∑ y : Ω × Profile S, P.weight y.1 y.2 = 1 := by
  rw [Fintype.sum_prod_type]; exact P.total

/-- Lower Hoeffding tail of an empirical market average under `μ^{⊗n}`. -/
theorem power_tail_lower (P : Information Ω (Profile S)) {n : ℕ} (hn : 0 < n)
    (f : Ω × Profile S → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∑ θ, ∑ s, (power P n).weight θ s *
      (if (1 / n : ℝ) * ∑ k, f (θ k, market s k) ≤ mean P f - ξ then 1 else 0) ≤
      Real.exp (-2 * n * ξ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sum_power_reindex P n (fun x ↦ if (1 / n : ℝ) * ∑ k, f (x k) ≤ mean P f - ξ then 1 else 0)]
  have h := hoeffding_average_lower (X := fun _ ↦ Ω × Profile S) hn
    (fun _ y ↦ P.weight y.1 y.2) (fun _ y ↦ P.nonneg _ _) (fun _ ↦ weight_total P)
    (fun _ y ↦ f y) (fun _ y ↦ hf y) hξ
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)) h
  congr 1
  congr 1
  apply propext
  simp only [mean_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sub, ← mul_assoc, one_div_mul_cancel hn'.ne', one_mul]
  constructor <;> intro h <;> linarith

/-- Upper Hoeffding tail of an empirical market average under `μ^{⊗n}`. -/
theorem power_tail_upper (P : Information Ω (Profile S)) {n : ℕ} (hn : 0 < n)
    (f : Ω × Profile S → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∑ θ, ∑ s, (power P n).weight θ s *
      (if mean P f + ξ ≤ (1 / n : ℝ) * ∑ k, f (θ k, market s k) then 1 else 0) ≤
      Real.exp (-2 * n * ξ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sum_power_reindex P n (fun x ↦ if mean P f + ξ ≤ (1 / n : ℝ) * ∑ k, f (x k) then 1 else 0)]
  have h := hoeffding_average (X := fun _ ↦ Ω × Profile S) hn
    (fun _ y ↦ P.weight y.1 y.2) (fun _ y ↦ P.nonneg _ _) (fun _ ↦ weight_total P)
    (fun _ y ↦ f y) (fun _ y ↦ hf y) hξ
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_)) h
  congr 1
  congr 1
  apply propext
  simp only [mean_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sub, ← mul_assoc, one_div_mul_cancel hn'.ne', one_mul]
  constructor <;> intro h <;> linarith

end Reindex

/-! ### Exact reproductions of a deterministic (point) outcome -/

section Reproduction
variable {Ω S T A : Type} [Fintype Ω] [Fintype S] [Fintype T] [Fintype A]

/-- The source rule that recommends `emb s` at signal `s`. -/
def pointRule (emb : S → A) : Ω → S → Law A := fun _ s ↦ point (emb s)

theorem point_apply [DecidableEq A] (x y : A) : point x y = if x = y then 1 else 0 := by
  by_cases h : x = y <;> simp [point, h]

theorem expected_point (x : A) (f : A → ℝ) : Rows.expected (point x) f = f x := by
  classical
  unfold Rows.expected
  simp_rw [point_apply]
  simp

/-- An exact reproduction of a deterministic injective recommendation yields a coupling
`Γ(ω, s, t) = ν(ω, t) τ(emb s | ω, t)` of the two structures; every expectation under the
reproduction is an expectation under `Γ`. -/
theorem reproduction_coupling (P : Information Ω S) (Q : Information Ω T) (emb : S → A)
    (hemb : Function.Injective emb) (τ : Ω → T → Law A)
    (hτ : Comparison.sameOutcome P Q (pointRule emb) τ) :
    ∃ Γ : Coupling P Q, ∀ ω t (F : A → ℝ),
      Q.weight ω t * Rows.expected (τ ω t) F = ∑ s, Γ.weight ω s t * F (emb s) := by
  classical
  have hzero : ∀ ω t a, a ∉ univ.image emb → Q.weight ω t * τ ω t a = 0 := by
    intro ω t a ha
    have h := hτ ω a
    have hr : ∑ s, P.weight ω s * pointRule emb ω s a = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have : emb s ≠ a := fun h ↦ ha (Finset.mem_image.mpr ⟨s, mem_univ _, h⟩)
      simp [pointRule, point_apply, this]
    rw [hr] at h
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ mul_nonneg (Q.nonneg _ _)
      ((τ ω t).nonneg a))).mp h t (mem_univ _)
  have key : ∀ ω t (F : A → ℝ), ∑ s, Q.weight ω t * τ ω t (emb s) * F (emb s) =
      Q.weight ω t * Rows.expected (τ ω t) F := by
    intro ω t F
    unfold Rows.expected
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (subset_univ (univ.image emb)) (fun a _ ha ↦ by
      rw [← mul_assoc, hzero ω t a ha, zero_mul])]
    rw [Finset.sum_image (fun x _ y _ h ↦ hemb h)]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  refine ⟨{ weight := fun ω s t ↦ Q.weight ω t * τ ω t (emb s)
            nonneg := fun ω s t ↦ mul_nonneg (Q.nonneg _ _) ((τ ω t).nonneg _)
            left := fun ω s ↦ ?_
            right := fun ω t ↦ ?_ }, fun ω t F ↦ (key ω t F).symm⟩
  · rw [hτ ω (emb s)]
    simp only [pointRule, point_apply, hemb.eq_iff]
    simp
  · have h := key ω t (fun _ ↦ 1)
    simp only [mul_one] at h
    rw [h]
    unfold Rows.expected
    simp only [mul_one]
    have := (τ ω t).sum_one
    unfold mass at this
    rw [this, mul_one]

end Reproduction

/-! ### Binary forecasting structures and the random-group argument -/

section Binary
variable {I : Type} [Fintype I] [DecidableEq I]

/-- `P` is a binary forecasting structure with accuracy `α`: uniform binary state, binary
forecasts, and `Pr(θ = b, s_i = b') = (α if b = b' else 1 - α) / 2` for every player. -/
def IsBinary (P : Information Bool (Profile (fun _ : I ↦ Bool))) (α : ℝ) : Prop :=
  ∀ i θ b, ∑ s, (if s i = b then P.weight θ s else 0) = (if b = θ then α else 1 - α) / 2

theorem IsBinary.prior {P : Information Bool (Profile (fun _ : I ↦ Bool))} {α : ℝ}
    (h : IsBinary P α) (i : I) (θ : Bool) : P.prior θ = 1 / 2 := by
  have h1 := h i θ true
  have h2 := h i θ false
  unfold Information.prior mass
  have : ∑ s, P.weight θ s = ∑ s, (if s i = true then P.weight θ s else 0) +
      ∑ s, (if s i = false then P.weight θ s else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    cases s i <;> simp
  rw [this, h1, h2]
  cases θ <;> simp <;> ring

/-- Restriction of a forecast profile to the group `E` (other coordinates set to `false`). -/
def restr (E : Finset I) (s : I → Bool) : I → Bool := fun i ↦ if i ∈ E then s i else false

/-- The law of `(θ, s_E)` under `P`. -/
def lawE (P : Information Bool (Profile (fun _ : I ↦ Bool))) (E : Finset I) (θ : Bool)
    (y : I → Bool) : ℝ :=
  ∑ s, if restr E s = y then P.weight θ s else 0

/-- `TV(μ_{θ, s_E}, ν_{θ, t_E})`. -/
def tvE (P Q : Information Bool (Profile (fun _ : I ↦ Bool))) (E : Finset I) : ℝ :=
  tv (fun p : Bool × (I → Bool) ↦ lawE P E p.1 p.2) (fun p ↦ lawE Q E p.1 p.2)

/-- The joint laws of `(θ, s_E)` and `(θ, t_E)` agree. -/
def LawsAgree (P Q : Information Bool (Profile (fun _ : I ↦ Bool))) (E : Finset I) : Prop :=
  ∀ θ y, lawE P E θ y = lawE Q E θ y

/-- The family `𝓗` of minimal non-compatible groups. -/
def minimalBad (P Q : Information Bool (Profile (fun _ : I ↦ Bool))) : Finset (Finset I) := by
  classical
  exact univ.filter fun E ↦ ¬ Compatible P Q E ∧ ∀ F, F ⊂ E → Compatible P Q F

variable (P Q : Information Bool (Profile (fun _ : I ↦ Bool)))

theorem mem_minimalBad {E : Finset I} :
    E ∈ minimalBad P Q ↔ ¬ Compatible P Q E ∧ ∀ F, F ⊂ E → Compatible P Q F := by
  unfold minimalBad; simp

/-- Every non-compatible group contains a minimal non-compatible group. -/
theorem exists_minimalBad_subset (J : Finset I) (hJ : ¬ Compatible P Q J) :
    ∃ E ∈ minimalBad P Q, E ⊆ J := by
  induction J using Finset.strongInduction with
  | H J ih =>
    by_cases h : ∀ F, F ⊂ J → Compatible P Q F
    · exact ⟨J, (mem_minimalBad P Q).mpr ⟨hJ, h⟩, subset_rfl⟩
    · push Not at h
      obtain ⟨F, hF, hFc⟩ := h
      obtain ⟨E, hE, hEF⟩ := ih F hF hFc
      exact ⟨E, hE, hEF.trans hF.subset⟩

/-- `∆ = min_{E ∈ 𝓗} TV(μ_{θ,s_E}, ν_{θ,t_E})` (`0` if `𝓗 = ∅`). -/
def Delta : ℝ :=
  if h : (minimalBad P Q).Nonempty then (minimalBad P Q).inf' h (tvE P Q) else 0

/-- `max_{E ∈ 𝓗} |E|`. -/
def maxBad : ℕ := (minimalBad P Q).sup Finset.card

/-- `d = ∆ / (2 max_{E ∈ 𝓗} |E|)`. -/
def dist : ℝ := Delta P Q / (2 * maxBad P Q)

theorem Delta_le {E : Finset I} (hE : E ∈ minimalBad P Q) : Delta P Q ≤ tvE P Q E := by
  have h : (minimalBad P Q).Nonempty := ⟨E, hE⟩
  unfold Delta; simp only [h, ↓reduceDIte]; exact Finset.inf'_le _ hE

theorem tvE_nonneg (E : Finset I) : 0 ≤ tvE P Q E := by
  unfold tvE tv; positivity

theorem Delta_nonneg : 0 ≤ Delta P Q := by
  unfold Delta
  split_ifs with h
  · exact (Finset.le_inf'_iff _ _).mpr fun E _ ↦ tvE_nonneg P Q E
  · exact le_rfl

theorem dist_nonneg : 0 ≤ dist P Q := by
  unfold dist; have := Delta_nonneg P Q; positivity

theorem card_le_maxBad {E : Finset I} (hE : E ∈ minimalBad P Q) : E.card ≤ maxBad P Q :=
  Finset.le_sup (f := Finset.card) hE

/-! ### The separating event `Z_E` -/

theorem sum_restr (E : Finset I) (g h : (I → Bool) → ℝ) :
    ∑ x, g x * h (restr E x) = ∑ y, (∑ x, if restr E x = y then g x else 0) * h y := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- The market statistic `1{(θ, s_E) ∈ Z_E}` with `Z_E = {μ_{θ,s_E} > ν_{θ,t_E}}`. -/
def fE (E : Finset I) (p : Bool × Profile (fun _ : I ↦ Bool)) : ℝ :=
  if lawE Q E p.1 (restr E p.2) < lawE P E p.1 (restr E p.2) then 1 else 0

theorem fE_mem (E : Finset I) (p : Bool × Profile (fun _ : I ↦ Bool)) :
    fE P Q E p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold fE; split_ifs <;> norm_num

theorem mean_eq_lawE (R : Information Bool (Profile (fun _ : I ↦ Bool))) (E : Finset I) :
    mean R (fE P Q E) = ∑ ω, ∑ y, lawE R E ω y *
      (if lawE Q E ω y < lawE P E ω y then 1 else 0) := by
  unfold mean
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  exact sum_restr E (R.weight ω) (fun y ↦ if lawE Q E ω y < lawE P E ω y then 1 else 0)

theorem sum_lawE (R : Information Bool (Profile (fun _ : I ↦ Bool))) (E : Finset I) :
    ∑ ω, ∑ y, lawE R E ω y = 1 := by
  rw [← R.total]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have := sum_restr E (R.weight ω) (fun _ ↦ 1)
  simp only [mul_one] at this
  rw [this]; rfl

/-- `μ(Z_E) - ν(Z_E) = TV(μ_{θ,s_E}, ν_{θ,t_E})`. -/
theorem mean_fE_sub (E : Finset I) :
    mean P (fE P Q E) - mean Q (fE P Q E) = tvE P Q E := by
  rw [mean_eq_lawE, mean_eq_lawE]
  unfold tvE tv
  rw [Fintype.sum_prod_type]
  have hp : ∀ ω y, lawE P E ω y * (if lawE Q E ω y < lawE P E ω y then (1:ℝ) else 0) -
      lawE Q E ω y * (if lawE Q E ω y < lawE P E ω y then 1 else 0) =
      (|lawE P E ω y - lawE Q E ω y| + (lawE P E ω y - lawE Q E ω y)) / 2 := by
    intro ω y
    split_ifs with h
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  have h1 := sum_lawE P E
  have h2 := sum_lawE Q E
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, hp]
  have h3 : ∑ ω, ∑ y, (lawE P E ω y - lawE Q E ω y) / 2 = 0 := by
    simp only [← Finset.sum_div, Finset.sum_sub_distrib, h1, h2]; ring
  simp only [add_div, Finset.sum_add_distrib, h3, add_zero, Finset.sum_div]

theorem tvE_pos (E : Finset I) (h : ¬ LawsAgree P Q E) : 0 < tvE P Q E := by
  unfold LawsAgree at h
  push Not at h
  obtain ⟨θ, y, hne⟩ := h
  unfold tvE tv
  have : 0 < ∑ p : Bool × (I → Bool), |lawE P E p.1 p.2 - lawE Q E p.1 p.2| :=
    Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨(θ, y), mem_univ _, abs_pos.mpr (sub_ne_zero.mpr hne)⟩
  positivity

/-- With the gluing half of Lemma 4.2 (equal joint laws imply compatibility) as hypothesis,
`∆ > 0` as soon as `𝓗 ≠ ∅`. -/
theorem Delta_pos (hglue : ∀ E, LawsAgree P Q E → Compatible P Q E)
    (hH : (minimalBad P Q).Nonempty) : 0 < Delta P Q := by
  unfold Delta
  simp only [hH, ↓reduceDIte]
  refine (Finset.lt_inf'_iff _).mpr fun E hE ↦ tvE_pos P Q E fun h ↦ ?_
  exact ((mem_minimalBad P Q).mp hE).1 (hglue E h)

/-! ### Expectations under a coupling -/

section CExp
variable {Ω' S' T' : Type} [Fintype Ω'] [Fintype S'] [Fintype T']
  {P' : Information Ω' S'} {Q' : Information Ω' T'}

/-- Expectation under a coupling. -/
def cexp (Γ : Coupling P' Q') (f : Ω' → S' → T' → ℝ) : ℝ :=
  ∑ ω, ∑ s, ∑ t, Γ.weight ω s t * f ω s t

theorem cexp_mono (Γ : Coupling P' Q') {f g : Ω' → S' → T' → ℝ}
    (h : ∀ ω s t, f ω s t ≤ g ω s t) : cexp Γ f ≤ cexp Γ g :=
  sum_le_sum fun ω _ ↦ sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦
    mul_le_mul_of_nonneg_left (h ω s t) (Γ.nonneg _ _ _)

theorem cexp_add (Γ : Coupling P' Q') (f g : Ω' → S' → T' → ℝ) :
    cexp Γ (fun ω s t ↦ f ω s t + g ω s t) = cexp Γ f + cexp Γ g := by
  unfold cexp; simp only [mul_add, Finset.sum_add_distrib]

theorem cexp_sub (Γ : Coupling P' Q') (f g : Ω' → S' → T' → ℝ) :
    cexp Γ (fun ω s t ↦ f ω s t - g ω s t) = cexp Γ f - cexp Γ g := by
  unfold cexp; simp only [mul_sub, Finset.sum_sub_distrib]

theorem cexp_const_mul (Γ : Coupling P' Q') (c : ℝ) (f : Ω' → S' → T' → ℝ) :
    cexp Γ (fun ω s t ↦ c * f ω s t) = c * cexp Γ f := by
  unfold cexp; simp only [Finset.mul_sum]; congr 1; ext; congr 1; ext; congr 1; ext; ring

theorem cexp_one (Γ : Coupling P' Q') : cexp Γ (fun _ _ _ ↦ 1) = 1 := by
  unfold cexp; simp only [mul_one]; exact coupling_total Γ

theorem cexp_finset_sum {ι : Type} (K : Finset ι) (Γ : Coupling P' Q')
    (f : ι → Ω' → S' → T' → ℝ) :
    cexp Γ (fun ω s t ↦ ∑ j ∈ K, f j ω s t) = ∑ j ∈ K, cexp Γ (f j) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [cexp]
  | insert a K ha ih =>
    simp only [Finset.sum_insert ha]
    rw [cexp_add, ih]

theorem cexp_left (Γ : Coupling P' Q') (f : Ω' → S' → ℝ) :
    cexp Γ (fun ω s _ ↦ f ω s) = ∑ ω, ∑ s, P'.weight ω s * f ω s := by
  unfold cexp
  refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul, Γ.left]

theorem cexp_right (Γ : Coupling P' Q') (g : Ω' → T' → ℝ) :
    cexp Γ (fun ω _ t ↦ g ω t) = ∑ ω, ∑ t, Q'.weight ω t * g ω t := by
  unfold cexp
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_mul, Γ.right]

end CExp

/-! ### The random-group lower bound -/

theorem ind_mem (p : Prop) [Decidable p] : (if p then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  split_ifs <;> norm_num

/-- **Random-group bound (proof of Proposition 5.1).** For every coupling `Γ` of `μ^{⊗n}` and
`ν^{⊗n}` some player `i` has, with `Γ`-probability at least `L - 2|𝓗| e^{-n∆²/8}`, original
and new forecast vectors at Hamming distance at least `d n`. -/
theorem exists_far_player [Nonempty I] (hprior : P.prior = Q.prior) {n : ℕ} (hn : 0 < n)
    (Γ : Coupling (power P n) (power Q n)) :
    ∃ i, limitValue P Q - 2 * (minimalBad P Q).card * Real.exp (-(n * Delta P Q ^ 2 / 8)) ≤
      ∑ θ, ∑ s, ∑ t, Γ.weight θ s t *
        (if dist P Q * n ≤ (hammingDist (s i) (t i) : ℝ) then 1 else 0) := by
  classical
  set H := minimalBad P Q with hHdef
  set Δ := Delta P Q with hΔdef
  set dd := dist P Q with hdddef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔ0 : 0 ≤ Δ := Delta_nonneg P Q
  have hdd0 : 0 ≤ dd := dist_nonneg P Q
  have hexp : Real.exp (-2 * n * (Δ / 4) ^ 2) = Real.exp (-(n * Δ ^ 2 / 8)) := by
    congr 1; ring
  set e := Real.exp (-(n * Δ ^ 2 / 8))
  let badS : Finset I → (Fin n → Bool) → Profile (fun _ : I ↦ Fin n → Bool) → Prop :=
    fun E θ s ↦ (1 / n : ℝ) * ∑ k, fE P Q E (θ k, market s k) ≤ mean P (fE P Q E) - Δ / 4
  let badT : Finset I → (Fin n → Bool) → Profile (fun _ : I ↦ Fin n → Bool) → Prop :=
    fun E θ t ↦ mean Q (fE P Q E) + Δ / 4 ≤ (1 / n : ℝ) * ∑ k, fE P Q E (θ k, market t k)
  let good : (Fin n → Bool) → Profile (fun _ : I ↦ Fin n → Bool) →
      Profile (fun _ : I ↦ Fin n → Bool) → Prop :=
    fun θ s t ↦ ∀ E ∈ H, ¬ badS E θ s ∧ ¬ badT E θ t
  have far : ∀ θ s t, good θ s t → ∀ E ∈ H, ∃ j ∈ E,
      dd * n ≤ (hammingDist (s j) (t j) : ℝ) := by
    intro θ s t hg E hE
    obtain ⟨h1, h2⟩ := hg E hE
    simp only [badS, badT, not_le] at h1 h2
    have htv := Delta_le P Q hE
    have hmean := mean_fE_sub P Q E
    set A := ∑ k, fE P Q E (θ k, market s k)
    set B := ∑ k, fE P Q E (θ k, market t k)
    have hX : Δ / 2 < (1 / n : ℝ) * A - (1 / n) * B := by linarith
    have hAB : A - B = n * ((1 / n : ℝ) * A - (1 / n) * B) := by field_simp
    have hdiff : (n : ℝ) * (Δ / 2) < A - B := by
      rw [hAB]; exact mul_lt_mul_of_pos_left hX hn'
    have hterm : ∀ k, fE P Q E (θ k, market s k) - fE P Q E (θ k, market t k) ≤
        ∑ j ∈ E, (if s j k ≠ t j k then (1 : ℝ) else 0) := by
      intro k
      have hnn : 0 ≤ ∑ j ∈ E, (if s j k ≠ t j k then (1 : ℝ) else 0) :=
        sum_nonneg fun j _ ↦ (ind_mem _).1
      by_cases hr : restr E (market s k) = restr E (market t k)
      · simp only [fE, hr, sub_self]; exact hnn
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hr
        have hjE : j ∈ E := by
          by_contra hjE; simp [restr, hjE] at hj
        have hst : s j k ≠ t j k := by
          simpa [restr, hjE, market] using hj
        have h1 : (1 : ℝ) ≤ ∑ j ∈ E, (if s j k ≠ t j k then (1 : ℝ) else 0) := by
          have := Finset.single_le_sum (f := fun j ↦ if s j k ≠ t j k then (1 : ℝ) else 0)
            (fun j _ ↦ (ind_mem _).1) hjE
          simpa [hst] using this
        have := (fE_mem P Q E (θ k, market s k)).2
        have := (fE_mem P Q E (θ k, market t k)).1
        linarith
    have hsum : ∑ k, ∑ j ∈ E, (if s j k ≠ t j k then (1 : ℝ) else 0) =
        ∑ j ∈ E, (hammingDist (s j) (t j) : ℝ) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [hammingDist, Finset.natCast_card_filter]
    have hAB2 : A - B ≤ ∑ j ∈ E, (hammingDist (s j) (t j) : ℝ) := by
      rw [← hsum]; simp only [A, B, ← Finset.sum_sub_distrib]; exact sum_le_sum fun k _ ↦ hterm k
    by_contra hcon
    push Not at hcon
    have hle : ∑ j ∈ E, (hammingDist (s j) (t j) : ℝ) ≤ E.card * (dd * n) := by
      calc _ ≤ ∑ _j ∈ E, dd * n := sum_le_sum fun j hj ↦ (hcon j hj).le
        _ = _ := by simp
    have hM : (E.card : ℝ) ≤ maxBad P Q := by exact_mod_cast card_le_maxBad P Q hE
    have hEne : E.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact ((mem_minimalBad P Q).mp hE).1 (compatible_empty P Q hprior)
    have hMpos : (0 : ℝ) < maxBad P Q := by
      have := hEne.card_pos
      have : (1 : ℝ) ≤ E.card := by exact_mod_cast this
      linarith
    have hdd : (maxBad P Q : ℝ) * dd = Δ / 2 := by
      simp only [hdddef, dist, hΔdef]; field_simp
    have h3 : (E.card : ℝ) * (dd * n) ≤ maxBad P Q * (dd * n) :=
      mul_le_mul_of_nonneg_right hM (by positivity)
    have h4 : (maxBad P Q : ℝ) * (dd * n) = n * (Δ / 2) := by rw [← hdd]; ring
    linarith
  -- the random group
  let Jh : (Fin n → Bool) → Profile (fun _ : I ↦ Fin n → Bool) →
      Profile (fun _ : I ↦ Fin n → Bool) → Finset I := fun θ s t ↦
    if good θ s t then univ.filter (fun j ↦ (hammingDist (s j) (t j) : ℝ) < dd * n) else ∅
  have hJh : ∀ θ s t, Compatible P Q (Jh θ s t) := by
    intro θ s t
    by_cases hg : good θ s t
    · simp only [Jh, hg, ↓reduceIte]
      by_contra hc
      obtain ⟨E, hE, hEJ⟩ := exists_minimalBad_subset P Q _ hc
      obtain ⟨j, hj, hfar⟩ := far θ s t hg E hE
      have := (mem_filter.mp (hEJ hj)).2
      linarith
    · simp only [Jh, hg, ↓reduceIte]
      exact compatible_empty P Q hprior
  let lot : Lottery (Compatible P Q) :=
    { weight := fun J ↦ ∑ θ, ∑ s, ∑ t, Γ.weight θ s t * (if Jh θ s t = J then 1 else 0)
      nonneg := fun J ↦ sum_nonneg fun θ _ ↦ sum_nonneg fun s _ ↦ sum_nonneg fun t _ ↦
        mul_nonneg (Γ.nonneg _ _ _) (by split <;> norm_num)
      total := by
        rw [Finset.sum_comm]
        refine (sum_congr rfl fun θ _ ↦ ?_).trans (coupling_total Γ)
        rw [Finset.sum_comm]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.mul_sum]
        simp
      support := fun J hJ ↦ sum_eq_zero fun θ _ ↦ sum_eq_zero fun s _ ↦ sum_eq_zero fun t _ ↦ by
        have : Jh θ s t ≠ J := fun h ↦ hJ (h ▸ hJh θ s t)
        simp [this] }
  obtain ⟨i, hi⟩ := exists_cover_le lot
  refine ⟨i, ?_⟩
  have hcover : lot.cover i = cexp Γ (fun θ s t ↦ if i ∈ Jh θ s t then 1 else 0) := by
    unfold Lottery.cover cexp
    simp only [lot]
    simp_rw [← Finset.sum_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter, Finset.sum_eq_single (Jh θ s t)]
    · simp
    · intro b _ hb
      have : ¬ (Jh θ s t = b) := fun h ↦ hb h.symm
      simp [this]
    · simp
  have hmiss : ∀ θ s t, (1 : ℝ) - (if i ∈ Jh θ s t then 1 else 0) ≤
      ∑ E ∈ H, ((if badS E θ s then 1 else 0) + (if badT E θ t then 1 else 0)) +
        (if dd * n ≤ (hammingDist (s i) (t i) : ℝ) then 1 else 0) := by
    intro θ s t
    have hnn : 0 ≤ ∑ E ∈ H, ((if badS E θ s then (1 : ℝ) else 0) +
        (if badT E θ t then 1 else 0)) :=
      sum_nonneg fun E _ ↦ add_nonneg (ind_mem _).1 (ind_mem _).1
    have hJ0 := (ind_mem (i ∈ Jh θ s t)).1
    by_cases hg : good θ s t
    · by_cases hf : dd * n ≤ (hammingDist (s i) (t i) : ℝ)
      · simp only [hf, ↓reduceIte]; linarith
      · have : i ∈ Jh θ s t := by
          simp only [Jh, hg, ↓reduceIte, mem_filter, mem_univ, true_and]
          exact lt_of_not_ge hf
        simp only [this, ↓reduceIte, sub_self]
        exact add_nonneg hnn (ind_mem _).1
    · simp only [good, not_forall] at hg
      obtain ⟨E, hE, hb⟩ := hg
      have h1 : (1 : ℝ) ≤ (if badS E θ s then 1 else 0) + (if badT E θ t then 1 else 0) := by
        by_cases h1 : badS E θ s
        · simp only [h1, ↓reduceIte]; linarith [(ind_mem (badT E θ t)).1]
        · have h2 : badT E θ t := by tauto
          simp only [h2, ↓reduceIte]; linarith [(ind_mem (badS E θ s)).1]
      have := Finset.single_le_sum (f := fun E ↦ (if badS E θ s then (1 : ℝ) else 0) +
        (if badT E θ t then 1 else 0)) (fun E _ ↦ add_nonneg (ind_mem _).1 (ind_mem _).1) hE
      linarith [(ind_mem (dd * n ≤ (hammingDist (s i) (t i) : ℝ))).1]
  have hS : ∀ E ∈ H, cexp Γ (fun θ s _ ↦ if badS E θ s then 1 else 0) ≤ e := by
    intro E _
    rw [cexp_left, ← hexp]
    exact power_tail_lower P hn (fE P Q E) (fE_mem P Q E) (by positivity)
  have hT : ∀ E ∈ H, cexp Γ (fun θ _ t ↦ if badT E θ t then 1 else 0) ≤ e := by
    intro E _
    rw [cexp_right, ← hexp]
    exact power_tail_upper Q hn (fE P Q E) (fE_mem P Q E) (by positivity)
  have hmain := cexp_mono Γ (fun θ s t ↦ hmiss θ s t)
  rw [cexp_sub, cexp_one, ← hcover, cexp_add, cexp_finset_sum] at hmain
  simp only [cexp_add] at hmain
  have hsumle : ∑ E ∈ H, (cexp Γ (fun θ s _ ↦ if badS E θ s then 1 else 0) +
      cexp Γ (fun θ _ t ↦ if badT E θ t then 1 else 0)) ≤ ∑ _E ∈ H, (e + e) :=
    sum_le_sum fun E hE ↦ add_le_add (hS E hE) (hT E hE)
  rw [Finset.sum_const, nsmul_eq_mul] at hsumle
  have hL : limitValue P Q ≤ 1 - lot.cover i := by unfold limitValue; linarith
  change _ ≤ cexp Γ _
  linarith

end Binary

end Sec5
end PrivateForecast
