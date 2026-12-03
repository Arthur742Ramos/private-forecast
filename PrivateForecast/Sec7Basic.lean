module

public import PrivateForecast.Defs
public import PrivateForecast.Hoeffding

/-!
# Section 7: the persistent-state model (definitions and tools)

* `fixPower P n` is the law `μ^{(n)}(θ, s^{1:n}) = π(θ) ∏ₖ μ(sᵏ | θ)` of Section 2.3: one state,
  and every player receives `n` signals that are conditionally independent given the state.
  The conditional law `μ(· | θ)` is `P.weight θ · / π(θ)`; on a state of prior zero the
  weight is `0` (as `π(θ) = 0`).
* `phi P i θ` is player `i`'s one-period experiment `ϕᵢ(θ) = μ(sᵢ ∈ · | θ)` (for the target
  structure, `phi Q i θ = ψᵢ(θ)`). On a state of prior zero it is an arbitrary fixed law; such
  states never carry weight below.
* `iid b n` is the law of an i.i.d. sample of length `n` from `b`.
* `ExpSmall f`: `f n ≤ C e^{-cn}` for all `n ≥ 1`, with closure lemmas.
* `classify A hA x`: the candidate law in `A` nearest (in `L¹`) to the empirical law of the
  sample `x` (ties broken arbitrarily), and `classify_error`: its error probability is
  exponentially small (Hoeffding).
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Persistent
open QIS
open scoped Classical

/-! ## Exponentially small sequences -/

/-- `f n ≤ C e^{-cn}` for all `n ≥ 1`, for some `c > 0` and `C ≥ 0`. -/
def ExpSmall (f : ℕ → ℝ) : Prop :=
  ∃ c > 0, ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n → f n ≤ C * Real.exp (-c * n)

namespace ExpSmall

theorem mono {f g : ℕ → ℝ} (hg : ExpSmall g) (h : ∀ n : ℕ, 1 ≤ n → f n ≤ g n) :
    ExpSmall f := by
  obtain ⟨c, hc, C, hC, hg⟩ := hg
  exact ⟨c, hc, C, hC, fun n hn ↦ (h n hn).trans (hg n hn)⟩

theorem zero : ExpSmall (fun _ ↦ 0) :=
  ⟨1, one_pos, 0, le_rfl, fun n _ ↦ by simp⟩

theorem exp {c : ℝ} (hc : 0 < c) {C : ℝ} (hC : 0 ≤ C) :
    ExpSmall (fun n ↦ C * Real.exp (-c * n)) :=
  ⟨c, hc, C, hC, fun _ _ ↦ le_rfl⟩

theorem add {f g : ℕ → ℝ} (hf : ExpSmall f) (hg : ExpSmall g) :
    ExpSmall (fun n ↦ f n + g n) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, h₁⟩ := hf
  obtain ⟨c₂, hc₂, C₂, hC₂, h₂⟩ := hg
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C₁ + C₂, by positivity, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have e₁ : Real.exp (-c₁ * n) ≤ Real.exp (-min c₁ c₂ * n) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ c₂])
  have e₂ : Real.exp (-c₂ * n) ≤ Real.exp (-min c₁ c₂ * n) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ c₂])
  calc f n + g n ≤ C₁ * Real.exp (-c₁ * n) + C₂ * Real.exp (-c₂ * n) :=
        add_le_add (h₁ n hn) (h₂ n hn)
    _ ≤ C₁ * Real.exp (-min c₁ c₂ * n) + C₂ * Real.exp (-min c₁ c₂ * n) :=
        add_le_add (mul_le_mul_of_nonneg_left e₁ hC₁) (mul_le_mul_of_nonneg_left e₂ hC₂)
    _ = (C₁ + C₂) * Real.exp (-min c₁ c₂ * n) := by ring

theorem const_mul {f : ℕ → ℝ} (hf : ExpSmall f) {k : ℝ} (hk : 0 ≤ k) :
    ExpSmall (fun n ↦ k * f n) := by
  obtain ⟨c, hc, C, hC, h⟩ := hf
  refine ⟨c, hc, k * C, mul_nonneg hk hC, fun n hn ↦ ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n hn) hk

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (h : ∀ j ∈ s, ExpSmall (f j)) :
    ExpSmall (fun n ↦ ∑ j ∈ s, f j n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add (h a (mem_insert_self a s)) (ih fun j hj ↦ h j (mem_insert_of_mem hj))

end ExpSmall

/-! ## Products over periods -/

section Iid
variable {Y : Type*} [Fintype Y]

theorem sum_prod_eq_one (b : Law Y) (n : ℕ) : ∑ z : Fin n → Y, ∏ k, b (z k) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) y ↦ b y)]
  have : ∑ y, b y = 1 := b.sum_one
  simp [this]

/-- The law of an i.i.d. sample of length `n` from `b`. -/
def iid (b : Law Y) (n : ℕ) : Law (Fin n → Y) where
  weight z := ∏ k, b (z k)
  nonneg _ := prod_nonneg fun _ _ ↦ b.nonneg _
  sum_one := sum_prod_eq_one b n

theorem iid_apply (b : Law Y) (n : ℕ) (z : Fin n → Y) : iid b n z = ∏ k, b (z k) := rfl

end Iid

/-! ## The persistent-state model -/

theorem prior_nonneg' {Ω X : Type} [Fintype Ω] [Fintype X]
    (P : Information Ω X) (θ : Ω) : 0 ≤ P.prior θ :=
  Finset.sum_nonneg fun s _ ↦ P.nonneg θ s

theorem sum_prior' {Ω X : Type} [Fintype Ω] [Fintype X]
    (P : Information Ω X) : ∑ θ, P.prior θ = 1 := P.total

theorem nonempty_state {Ω X : Type} [Fintype Ω] [Fintype X]
    (P : Information Ω X) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := P.total
  simp at this

theorem weight_eq_zero' {Ω X : Type} [Fintype Ω] [Fintype X]
    (P : Information Ω X) {θ : Ω} (h : P.prior θ = 0) (s : X) : P.weight θ s = 0 :=
  zero_of_mass_zero (P.nonneg θ) h s

section Persistent
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S : I → Type} [∀ i, Fintype (S i)]

theorem sum_market_prod {n : ℕ} (F : Fin n → Profile S → ℝ) :
    ∑ s : Profile (fun i ↦ Fin n → S i), ∏ k, F k (market s k) = ∏ k, ∑ p, F k p := by
  rw [Fintype.sum_equiv (marketEquiv S n) (fun s ↦ ∏ k, F k (market s k))
    (fun s ↦ ∏ k, F k (s k)) (fun _ ↦ rfl)]
  exact (Fintype.prod_sum F).symm

/-- The persistent-state law `μ^{(n)}(θ, s^{1:n}) = π(θ) ∏ₖ μ(sᵏ | θ)` (Section 2.3). -/
def fixPower (P : Information Ω (Profile S)) (n : ℕ) :
    Information Ω (Profile (fun i ↦ Fin n → S i)) where
  weight θ s := P.prior θ * ∏ k, (P.weight θ (market s k) / P.prior θ)
  nonneg θ s := mul_nonneg (prior_nonneg' P θ)
    (prod_nonneg fun k _ ↦ div_nonneg (P.nonneg _ _) (prior_nonneg' P θ))
  total := by
    have h : ∀ θ, ∑ s : Profile (fun i ↦ Fin n → S i),
        P.prior θ * ∏ k, (P.weight θ (market s k) / P.prior θ) = P.prior θ := by
      intro θ
      rw [← Finset.mul_sum, sum_market_prod (fun _ p ↦ P.weight θ p / P.prior θ)]
      by_cases hθ : P.prior θ = 0
      · simp [hθ]
      · have : ∑ p, P.weight θ p / P.prior θ = 1 := by
          rw [← Finset.sum_div]; exact div_self hθ
        simp [this]
    simp_rw [h]
    exact sum_prior' P

theorem fixPower_weight (P : Information Ω (Profile S)) (n : ℕ) (θ : Ω)
    (s : Profile (fun i ↦ Fin n → S i)) :
    (fixPower P n).weight θ s = P.prior θ * ∏ k, (P.weight θ (market s k) / P.prior θ) := rfl

theorem fixPower_prior (P : Information Ω (Profile S)) (n : ℕ) :
    (fixPower P n).prior = P.prior := by
  funext θ
  unfold Information.prior mass
  simp only [fixPower_weight]
  rw [← Finset.mul_sum, sum_market_prod (fun _ p ↦ P.weight θ p / P.prior θ)]
  change P.prior θ * _ = P.prior θ
  by_cases hθ : P.prior θ = 0
  · simp [hθ]
  · have : ∑ p, P.weight θ p / P.prior θ = 1 := by
      rw [← Finset.sum_div]; exact div_self hθ
    simp [this]

theorem fixPower_prior_eq {T : I → Type} [∀ i, Fintype (T i)]
    {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (h : P.prior = Q.prior) (n : ℕ) : (fixPower P n).prior = (fixPower Q n).prior := by
  rw [fixPower_prior, fixPower_prior, h]

theorem fixPower_weight_eq_zero (P : Information Ω (Profile S)) (n : ℕ) {θ : Ω}
    (h : P.prior θ = 0) (s : Profile (fun i ↦ Fin n → S i)) : (fixPower P n).weight θ s = 0 := by
  simp [fixPower_weight, h]

variable [∀ i, DecidableEq (S i)]

/-- The unnormalized marginal of player `i`'s one-period signal in state `θ`. -/
def marg (P : Information Ω (Profile S)) (i : I) (θ : Ω) (a : S i) : ℝ :=
  ∑ p, if p i = a then P.weight θ p else 0

theorem marg_nonneg (P : Information Ω (Profile S)) (i : I) (θ : Ω) (a : S i) :
    0 ≤ marg P i θ a :=
  Finset.sum_nonneg fun p _ ↦ by split_ifs <;> first | exact P.nonneg _ _ | exact le_rfl

theorem mass_marg (P : Information Ω (Profile S)) (i : I) (θ : Ω) :
    mass (marg P i θ) = P.prior θ := by
  unfold mass marg Information.prior mass
  rw [Finset.sum_comm]
  simp

variable [∀ i, Nonempty (S i)]

/-- Player `i`'s one-period experiment `ϕᵢ(θ) = μ(sᵢ ∈ · | θ)`. On states of prior zero it is a
fixed arbitrary law (these states carry no weight anywhere). -/
def phi (P : Information Ω (Profile S)) (i : I) (θ : Ω) : Law (S i) :=
  conditional (marg P i θ) (marg_nonneg P i θ) (point (Classical.arbitrary (S i)))

theorem phi_apply (P : Information Ω (Profile S)) (i : I) {θ : Ω} (hθ : P.prior θ ≠ 0)
    (a : S i) : phi P i θ a = marg P i θ a / P.prior θ := by
  have h := mass_mul_conditional (marg P i θ) (marg_nonneg P i θ)
    (point (Classical.arbitrary (S i))) a
  rw [mass_marg] at h
  change P.prior θ * phi P i θ a = _ at h
  field_simp
  linarith

/-- The marginal law of player `i`'s signal vector under `μ^{(n)}`: `π(θ) ∏ₖ ϕᵢ(θ)(xᵏ)`. -/
theorem sum_fixPower_ite (P : Information Ω (Profile S)) (n : ℕ) (i : I) (θ : Ω)
    (x : Fin n → S i) :
    ∑ s : Profile (fun i ↦ Fin n → S i), (if s i = x then (fixPower P n).weight θ s else 0) =
      P.prior θ * ∏ k, phi P i θ (x k) := by
  by_cases hθ : P.prior θ = 0
  · simp [fixPower_weight_eq_zero P n hθ, hθ]
  have h1 : ∀ s : Profile (fun i ↦ Fin n → S i),
      (if s i = x then (fixPower P n).weight θ s else 0) =
        P.prior θ * ∏ k, (if market s k i = x k then P.weight θ (market s k) / P.prior θ
          else 0) := by
    intro s
    rw [fixPower_weight]
    by_cases hs : s i = x
    · simp [hs, market]
    · have : ∃ k, ¬ s i k = x k := by
        by_contra hc
        push Not at hc
        exact hs (funext hc)
      obtain ⟨k, hk⟩ := this
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), Finset.prod_eq_zero (mem_univ k) (by simp [market, hk]), mul_zero]
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_market_prod (fun k p ↦
    if p i = x k then P.weight θ p / P.prior θ else 0)]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [phi_apply P i hθ, marg, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- Expectations of functions of player `i`'s signal vector under `μ^{(n)}`. -/
theorem sum_fixPower_comp (P : Information Ω (Profile S)) (n : ℕ) (i : I) (θ : Ω)
    (G : (Fin n → S i) → ℝ) :
    ∑ s : Profile (fun i ↦ Fin n → S i), (fixPower P n).weight θ s * G (s i) =
      P.prior θ * ∑ x : Fin n → S i, (∏ k, phi P i θ (x k)) * G x := by
  have h1 : ∀ s : Profile (fun i ↦ Fin n → S i), (fixPower P n).weight θ s * G (s i) =
      ∑ x : Fin n → S i, (if s i = x then (fixPower P n).weight θ s else 0) * G x := by
    intro s
    simp [ite_mul]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_mul, sum_fixPower_ite]
  ring

end Persistent

/-! ## Classification by the nearest candidate law -/

section Classify
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The empirical frequency of `y` in the sample `x`. -/
def empirical {n : ℕ} (x : Fin n → Y) (y : Y) : ℝ :=
  (1 / n : ℝ) * ∑ k, if x k = y then 1 else 0

/-- The `L¹` distance. -/
def l1 (p q : Y → ℝ) : ℝ := ∑ y, |p y - q y|

theorem l1_triangle (p q r : Y → ℝ) : l1 p r ≤ l1 p q + l1 q r := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ ↦ abs_sub_le _ _ _

theorem l1_comm (p q : Y → ℝ) : l1 p q = l1 q p := by
  simp only [l1, abs_sub_comm]

theorem l1_pos {a b : Law Y} (h : a ≠ b) : 0 < l1 a.weight b.weight := by
  by_contra hc
  push Not at hc
  have h0 : ∀ y, |a y - b y| = 0 := fun y ↦
    le_antisymm ((Finset.single_le_sum (f := fun y ↦ |a y - b y|)
      (fun y _ ↦ abs_nonneg _) (mem_univ y)).trans hc) (abs_nonneg _)
  apply h
  cases a; cases b
  congr
  funext y
  have := h0 y
  rw [abs_eq_zero, sub_eq_zero] at this
  exact this

/-- The candidate law in `A` nearest to the empirical law of `x`. -/
def classify (A : Finset (Law Y)) (hA : A.Nonempty) {n : ℕ} (x : Fin n → Y) : Law Y :=
  Classical.choose (A.exists_min_image (fun a ↦ l1 (empirical x) a.weight) hA)

theorem classify_mem (A : Finset (Law Y)) (hA : A.Nonempty) {n : ℕ} (x : Fin n → Y) :
    classify A hA x ∈ A :=
  (Classical.choose_spec (A.exists_min_image (fun a ↦ l1 (empirical x) a.weight) hA)).1

theorem classify_le (A : Finset (Law Y)) (hA : A.Nonempty) {n : ℕ} (x : Fin n → Y)
    {a : Law Y} (ha : a ∈ A) :
    l1 (empirical x) (classify A hA x).weight ≤ l1 (empirical x) a.weight :=
  (Classical.choose_spec (A.exists_min_image (fun a ↦ l1 (empirical x) a.weight) hA)).2 a ha

/-- **Hoeffding** for one empirical frequency. -/
theorem empirical_tail {n : ℕ} (hn : 0 < n) (a : Law Y) (y : Y) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ x : Fin n → Y, (∏ k, a (x k)) * (if ε ≤ |empirical x y - a y| then 1 else 0) ≤
      2 * Real.exp (-2 * n * ε ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set f : Fin n → Y → ℝ := fun _ z ↦ if z = y then 1 else 0
  have hf : ∀ k z, f k z ∈ Set.Icc (0 : ℝ) 1 := fun k z ↦ by
    simp only [f]; split_ifs <;> norm_num
  have hmean : ∀ k, ∑ z, a z * f k z = a y := fun k ↦ by simp [f]
  have hv : ∀ x : Fin n → Y, (1 / n : ℝ) * ∑ k, (f k (x k) - ∑ z, a z * f k z) =
      empirical x y - a y := by
    intro x
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl (fun k _ ↦ hmean k)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, empirical, f]
    field_simp
  have hp1 : ∀ k : Fin n, ∑ z, a z = 1 := fun _ ↦ a.sum_one
  have hup := hoeffding_average (X := fun _ : Fin n ↦ Y) hn (fun _ ↦ a.weight)
    (fun _ ↦ a.nonneg) hp1 f hf hε
  have hlo := hoeffding_average_lower (X := fun _ : Fin n ↦ Y) hn (fun _ ↦ a.weight)
    (fun _ ↦ a.nonneg) hp1 f hf hε
  simp only [hv] at hup hlo
  rw [two_mul]
  refine le_trans ?_ (add_le_add hup hlo)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun k _ ↦ a.nonneg _)
  set v := empirical x y - a y
  by_cases h : ε ≤ |v|
  · rcases le_abs'.mp h with h' | h'
    · simp only [h, h', ite_true]; split_ifs <;> norm_num
    · simp only [h, h', ite_true]; split_ifs <;> norm_num
  · simp only [h, ite_false]; split_ifs <;> norm_num

/-- **Classification error.** If the sample is i.i.d. from a candidate `a₀ ∈ A`, the nearest
candidate differs from `a₀` with exponentially small probability. -/
theorem classify_error (A : Finset (Law Y)) (hA : A.Nonempty) {a₀ : Law Y} (ha₀ : a₀ ∈ A) :
    ExpSmall (fun n ↦ ∑ x : Fin n → Y, (∏ k, a₀ (x k)) *
      (if classify A hA x = a₀ then 0 else 1)) := by
  have hY : (univ : Finset Y).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
    have := a₀.sum_one
    simp [mass] at this
  have hYn : Nonempty Y := hY.elim fun y _ ↦ ⟨y⟩
  have hcard : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  let ε : Law Y → ℝ := fun a ↦ l1 a₀.weight a.weight / (2 * Fintype.card Y)
  have hε : ∀ a ∈ A.erase a₀, 0 < ε a := fun a ha ↦
    div_pos (l1_pos (Finset.ne_of_mem_erase ha).symm) (by positivity)
  -- pointwise bound on the error indicator
  have hpt : ∀ {n : ℕ} (x : Fin n → Y), (if classify A hA x = a₀ then (0 : ℝ) else 1) ≤
      ∑ a ∈ A.erase a₀, ∑ y, (if ε a ≤ |empirical x y - a₀ y| then 1 else 0) := by
    intro n x
    have hnn : 0 ≤ ∑ a ∈ A.erase a₀, ∑ y,
        (if ε a ≤ |empirical x y - a₀ y| then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    by_cases hc : classify A hA x = a₀
    · simpa only [hc, ↓reduceIte] using hnn
    simp only [hc, ↓reduceIte]
    set a := classify A hA x
    have ha : a ∈ A.erase a₀ := Finset.mem_erase.mpr ⟨hc, classify_mem A hA x⟩
    have h1 : l1 a₀.weight a.weight ≤ 2 * l1 (empirical x) a₀.weight := by
      have t := l1_triangle a₀.weight (empirical x) a.weight
      have c := classify_le A hA x ha₀
      have e := l1_comm a₀.weight (empirical x)
      linarith
    obtain ⟨y, -, hy⟩ : ∃ y ∈ (univ : Finset Y), ε a ≤ |empirical x y - a₀ y| := by
      refine Finset.exists_le_of_sum_le hY ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have e : l1 (empirical x) a₀.weight = ∑ y, |empirical x y - a₀ y| := rfl
      have : (Fintype.card Y : ℝ) * ε a = l1 a₀.weight a.weight / 2 := by
        simp only [ε]; field_simp
      rw [this, ← e]; linarith
    calc (1 : ℝ) = if ε a ≤ |empirical x y - a₀ y| then 1 else 0 := by simp only [hy, ↓reduceIte]
      _ ≤ ∑ y, (if ε a ≤ |empirical x y - a₀ y| then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun y ↦ if ε a ≤ |empirical x y - a₀ y| then (1 : ℝ)
            else 0) (fun _ _ ↦ by split_ifs <;> norm_num) (mem_univ y)
      _ ≤ _ := Finset.single_le_sum (f := fun a ↦ ∑ y,
            (if ε a ≤ |empirical x y - a₀ y| then (1 : ℝ) else 0))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) ha
  have hsum : ExpSmall (fun n ↦ ∑ a ∈ A.erase a₀, ∑ _y : Y, 2 * Real.exp (-(2 * ε a ^ 2) * n)) :=
    ExpSmall.sum _ _ fun a ha ↦ ExpSmall.sum _ _ fun y _ ↦
      ExpSmall.exp (by have := hε a ha; positivity) (by norm_num)
  refine hsum.mono fun n hn ↦ ?_
  calc ∑ x : Fin n → Y, (∏ k, a₀ (x k)) * (if classify A hA x = a₀ then 0 else 1)
      ≤ ∑ x : Fin n → Y, (∏ k, a₀ (x k)) *
          ∑ a ∈ A.erase a₀, ∑ y, (if ε a ≤ |empirical x y - a₀ y| then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x)
          (prod_nonneg fun k _ ↦ a₀.nonneg _)
    _ = ∑ a ∈ A.erase a₀, ∑ y, ∑ x : Fin n → Y, (∏ k, a₀ (x k)) *
          (if ε a ≤ |empirical x y - a₀ y| then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ ≤ ∑ a ∈ A.erase a₀, ∑ _y : Y, 2 * Real.exp (-(2 * ε a ^ 2) * n) := by
        refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun y _ ↦ ?_
        have := empirical_tail (n := n) (by omega) a₀ y (hε a ha).le
        refine this.trans (le_of_eq ?_)
        congr 2
        ring

end Classify
end Persistent
end PrivateForecast
end
