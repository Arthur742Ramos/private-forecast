module

public import PrivateForecast.AppCApproxExamples
public import PrivateForecast.Sec6Tools
public import PrivateForecast.LeadingExample

/-!
# Order and metric properties of the cost

The parts of the order-and-metric proposition that were not yet Lean declarations.
Parts (a) (`R = 0` iff individual sufficiency) and (b) (the triangle inequality) were already
`cost_eq_zero_iff` and `cost_triangle`.

* (a), second half: `bceOutcomes_subset_of_cost_zero`.
* (c) monotonicity: `cost_mono_source`, `cost_mono_target`.
* (d) Lipschitz continuity: `cost_le_infoTV`, `abs_cost_sub_le`.
* (e) convexity in the target (`cost_mix_target_le`), and the failure of convexity in the
  source (`SourceExample.not_convex_source`).
* (f) asymmetry (`cost_not_symm`), the pseudometric `symCost`, and `symCost_eq_zero_iff`:
  `symCost` vanishes exactly when the two structures have the same obedient outcomes in
  every finite game.

Obedience in `bceOutcomes` is the ex-ante form (`QIS.Game.Within … 0`), which is quantified over
deviations that depend on the player's own signal and recommendation. `within_of_obedient`
shows that the interim form used by the companion library implies it.
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

/-! ### Interim obedience implies ex-ante obedience -/

section Within
variable {I Ω S : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype S]
  {Act Old : I → Type} [∀ i, Fintype (Act i)] [∀ i, Fintype (Old i)]

private theorem sum_cells {X R : Type} [Fintype X] [Fintype R] [DecidableEq R] (o : X → R)
    (w : X → ℝ) (F : R → X → ℝ) :
    ∑ r, ∑ x, (if o x = r then w x else 0) * F r x = ∑ x, w x * F (o x) x := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

theorem within_of_obedient (G : Game I Ω Act) (o : (i : I) → S → Old i) (P : Information Ω S)
    (σ : Ω → S → Law (Profile Act)) (h : G.Obedient o P σ) : G.Within o P σ 0 := by
  classical
  intro i d
  have hob : ∀ r, ∑ x : Ω × S, (if o i x.2 = r then P.weight x.1 x.2 else 0) *
        Rows.expected (σ x.1 x.2) (fun a ↦ G.utility i x.1 (Function.update a i (d r (a i)))) ≤
      ∑ x : Ω × S, (if o i x.2 = r then P.weight x.1 x.2 else 0) *
        Rows.expected (σ x.1 x.2) (G.utility i x.1) := by
    intro r
    have := h i r (d r)
    convert this
  have hdev : G.deviate o P σ i d = ∑ r, ∑ x : Ω × S,
      (if o i x.2 = r then P.weight x.1 x.2 else 0) *
        Rows.expected (σ x.1 x.2) (fun a ↦ G.utility i x.1 (Function.update a i (d r (a i)))) := by
    rw [sum_cells (fun x : Ω × S ↦ o i x.2) (fun x ↦ P.weight x.1 x.2)
      (fun r x ↦ Rows.expected (σ x.1 x.2)
        (fun a ↦ G.utility i x.1 (Function.update a i (d r (a i)))))]
    simp only [Game.deviate, payoff, Fintype.sum_prod_type]
  have hfol : G.follow P σ i = ∑ r, ∑ x : Ω × S,
      (if o i x.2 = r then P.weight x.1 x.2 else 0) *
        Rows.expected (σ x.1 x.2) (G.utility i x.1) := by
    rw [sum_cells (fun x : Ω × S ↦ o i x.2) (fun x ↦ P.weight x.1 x.2)
      (fun _ x ↦ Rows.expected (σ x.1 x.2) (G.utility i x.1))]
    simp only [Game.follow, payoff, Fintype.sum_prod_type]
  rw [hdev, hfol, sub_nonpos]
  exact sum_le_sum fun r _ ↦ hob r

end Within

namespace Properties

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T U : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, Fintype (U i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] [∀ i, Nonempty (U i)]

/-! ### (c) Monotonicity -/

/-- Improving the source (in the sense of individual sufficiency) can only lower the cost. -/
theorem cost_mono_source (P' : Information Ω (Profile U)) (P : Information Ω (Profile S))
    (Q : Information Ω (Profile T)) (h₁ : P'.prior = P.prior) (h₂ : P.prior = Q.prior)
    (hs : Compatible P' P univ) : cost P' Q ≤ cost P Q := by
  have := cost_triangle P' P Q h₁ h₂
  rw [(cost_eq_zero_iff P' P h₁).2 hs] at this
  linarith

/-- Garbling the target (in the sense of individual sufficiency) can only lower the cost. -/
theorem cost_mono_target (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (Q' : Information Ω (Profile U)) (h₁ : P.prior = Q.prior) (h₂ : Q.prior = Q'.prior)
    (hs : Compatible Q Q' univ) : cost P Q' ≤ cost P Q := by
  have := cost_triangle P Q Q' h₁ h₂
  rw [(cost_eq_zero_iff Q Q' h₂).2 hs] at this
  linarith

/-! ### (d) Lipschitz continuity -/

/-- Total variation between two structures with the same signal sets. -/
def infoTV {X : I → Type} [∀ i, Fintype (X i)] (P P' : Information Ω (Profile X)) : ℝ :=
  tv (fun x : Ω × Profile X ↦ P.weight x.1 x.2) (fun x ↦ P'.weight x.1 x.2)

theorem infoTV_symm {X : I → Type} [∀ i, Fintype (X i)] (P P' : Information Ω (Profile X)) :
    infoTV P P' = infoTV P' P := tv_symm _ _

theorem cost_le_infoTV [∀ i, DecidableEq (S i)] (P P' : Information Ω (Profile S))
    (h : P.prior = P'.prior) : cost P P' ≤ infoTV P P' := by
  unfold cost
  rw [operational_eq_statistical P P' h]
  exact eta_le_tv h

theorem cost_self [∀ i, DecidableEq (S i)] (P : Information Ω (Profile S)) : cost P P = 0 :=
  le_antisymm (by simpa [infoTV, tv] using cost_le_infoTV P P rfl)
    (cost_nonneg_le_one P P rfl).1

/-- `|R(μ, ν) - R(μ', ν')| ≤ TV(μ, μ') + TV(ν, ν')`. -/
theorem abs_cost_sub_le [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
    (P P' : Information Ω (Profile S)) (Q Q' : Information Ω (Profile T))
    (hP : P.prior = P'.prior) (hQ : P.prior = Q.prior) (hQ' : Q.prior = Q'.prior) :
    |cost P Q - cost P' Q'| ≤ infoTV P P' + infoTV Q Q' := by
  have h1 := cost_triangle P P' Q hP (hP ▸ hQ)
  have h2 := cost_triangle P' Q' Q (hP ▸ hQ ▸ hQ') hQ'.symm
  have h3 := cost_triangle P' P Q' hP.symm (hQ.trans hQ')
  have h4 := cost_triangle P Q Q' hQ hQ'
  have a1 := cost_le_infoTV P P' hP
  have a2 := cost_le_infoTV P' P hP.symm
  have a3 := cost_le_infoTV Q Q' hQ'
  have a4 := cost_le_infoTV Q' Q hQ'.symm
  rw [infoTV_symm] at a2 a4
  rw [abs_le]
  constructor <;> linarith

/-! ### (e) Convexity in the target -/

/-- The mixture `λ ν₁ + (1 - λ) ν₂` of two structures with the same signal sets. -/
def mixInfo {X : Type} [Fintype X] (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (Q₁ Q₂ : Information Ω X) : Information Ω X where
  weight ω t := x * Q₁.weight ω t + (1 - x) * Q₂.weight ω t
  nonneg ω t := add_nonneg (mul_nonneg h0 (Q₁.nonneg ω t))
    (mul_nonneg (by linarith) (Q₂.nonneg ω t))
  total := by
    simp only [sum_add_distrib, ← mul_sum, Q₁.total, Q₂.total]
    ring

theorem mixInfo_prior {X : Type} [Fintype X] (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (Q₁ Q₂ : Information Ω X) :
    (mixInfo x h0 h1 Q₁ Q₂).prior = fun ω ↦ x * Q₁.prior ω + (1 - x) * Q₂.prior ω := by
  funext ω
  simp only [Information.prior, mass, mixInfo, sum_add_distrib, ← mul_sum]

/-- Mixing couplings of a fixed source with two targets. -/
def mixTargetCoupling {X Y : Type} [Fintype X] [Fintype Y] {P : Information Ω X}
    {Q₁ Q₂ : Information Ω Y} (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (C₁ : Coupling P Q₁) (C₂ : Coupling P Q₂) : Coupling P (mixInfo x h0 h1 Q₁ Q₂) where
  weight ω s t := x * C₁.weight ω s t + (1 - x) * C₂.weight ω s t
  nonneg ω s t := add_nonneg (mul_nonneg h0 (C₁.nonneg ω s t))
    (mul_nonneg (by linarith) (C₂.nonneg ω s t))
  left ω s := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, C₁.left, C₂.left]; ring
  right ω t := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, C₁.right, C₂.right]; rfl

theorem mixTargetCoupling_rows {X Y O N : Type} [Fintype X] [Fintype Y] [Fintype O] [Fintype N]
    {P : Information Ω X} {Q₁ Q₂ : Information Ω Y} (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (C₁ : Coupling P Q₁) (C₂ : Coupling P Q₂) (o : X → O) (n : Y → N) :
    (mixTargetCoupling x h0 h1 C₁ C₂).rows o n =
      fun r z y ↦ ∑ j : Fin 2, ![x, 1 - x] j * ![C₁.rows o n r z y, C₂.rows o n r z y] j := by
  classical
  funext r z y
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold Coupling.rows
  by_cases h : o y.2 = r
  · simp only [h, ite_true, mixTargetCoupling, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    split <;> simp
  · simp [h]

/-- **Convexity in the target.** -/
theorem cost_mix_target_le (P : Information Ω (Profile S)) (Q₁ Q₂ : Information Ω (Profile T))
    (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (hp₁ : P.prior = Q₁.prior) (hp₂ : P.prior = Q₂.prior) :
    cost P (mixInfo x h0 h1 Q₁ Q₂) ≤ x * cost P Q₁ + (1 - x) * cost P Q₂ := by
  have hp : P.prior = (mixInfo x h0 h1 Q₁ Q₂).prior := by
    rw [mixInfo_prior, ← hp₁, ← hp₂]; funext ω; ring
  unfold cost
  rw [operational_eq_statistical P _ hp, operational_eq_statistical P _ hp₁,
    operational_eq_statistical P _ hp₂]
  obtain ⟨C₁, g₁, hg₁⟩ := IndependentProduct.optimal_rows (fun i (s : Profile S) ↦ s i)
    (fun i (t : Profile T) ↦ t i) (independentCoupling P Q₁ hp₁ uniform) (fun _ ↦ uniform)
  obtain ⟨C₂, g₂, hg₂⟩ := IndependentProduct.optimal_rows (fun i (s : Profile S) ↦ s i)
    (fun i (t : Profile T) ↦ t i) (independentCoupling P Q₂ hp₂ uniform) (fun _ ↦ uniform)
  have e₁ := IndependentProduct.eta_nonneg (fun i (s : Profile S) ↦ s i)
    (fun i (t : Profile T) ↦ t i) C₁ (fun _ ↦ uniform)
  have e₂ := IndependentProduct.eta_nonneg (fun i (s : Profile S) ↦ s i)
    (fun i (t : Profile T) ↦ t i) C₂ (fun _ ↦ uniform)
  let w : Fin 2 → ℝ := ![x, 1 - x]
  have hw : ∀ j, 0 ≤ w j := fun j ↦ by fin_cases j <;> simp [w] <;> linarith
  have hs : ∑ j, w j = 1 := by simp [w, Fin.sum_univ_two]
  refine IndependentProduct.eta_le_feasible _ _ (by positivity)
    (mixTargetCoupling x h0 h1 C₁ C₂)
    (fun i r ↦ mixLaw w hw hs (fun j ↦ ![g₁ i r, g₂ i r] j)) fun i ↦ ?_
  rw [mixTargetCoupling_rows]
  have hm := distance_mix_le w hw hs
    (fun j ↦ ![C₁.rows (fun s : Profile S ↦ s i) (fun t : Profile T ↦ t i),
      C₂.rows (fun s : Profile S ↦ s i) (fun t : Profile T ↦ t i)] j)
    (fun j ↦ ![g₁ i, g₂ i] j) (Rows.old (C₁.rows (fun s : Profile S ↦ s i)
      (fun t : Profile T ↦ t i))) (fun j ↦ by
        fin_cases j
        · rfl
        · funext r y
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [C₁.old_rows, C₂.old_rows])
  refine (le_of_eq_of_le ?_ hm).trans ?_
  · congr 1
  · simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hg₁ i, hg₂ i]

/-! ### (f) Asymmetry and the symmetrized cost -/

/-- `R` is not symmetric: in the leading example `R(μ, ν) = 3/28` and `R(ν, μ) = 1/16`. -/
theorem cost_not_symm :
    cost privateForecasts commonForecast ≠ cost commonForecast privateForecasts := by
  rw [cost_leading, cost_reverse]; norm_num

/-- The symmetrized cost `d(μ, ν) = max {R(μ, ν), R(ν, μ)}`. -/
def symCost (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) : ℝ :=
  max (cost P Q) (cost Q P)

theorem symCost_comm (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) :
    symCost P Q = symCost Q P := max_comm _ _

theorem symCost_nonneg (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (h : P.prior = Q.prior) : 0 ≤ symCost P Q :=
  (cost_nonneg_le_one P Q h).1.trans (le_max_left _ _)

theorem symCost_self [∀ i, DecidableEq (S i)] (P : Information Ω (Profile S)) :
    symCost P P = 0 := by
  simp [symCost, cost_self]

theorem symCost_triangle (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (H : Information Ω (Profile U)) (h₁ : P.prior = Q.prior) (h₂ : Q.prior = H.prior) :
    symCost P H ≤ symCost P Q + symCost Q H := by
  have a := cost_triangle P Q H h₁ h₂
  have b := cost_triangle H Q P h₂.symm h₁.symm
  unfold symCost
  refine max_le ?_ ?_
  · linarith [le_max_left (cost P Q) (cost Q P), le_max_left (cost Q H) (cost H Q)]
  · linarith [le_max_right (cost P Q) (cost Q P), le_max_right (cost Q H) (cost H Q)]

/-! ### BCE outcomes -/

/-- The state–action laws of ex-ante obedient rules (`QIS.Game.Within … 0`). -/
def bceOutcomes {X : I → Type} [∀ i, Fintype (X i)] {A : I → Type} [∀ i, Fintype (A i)]
    (G : Game I Ω A) (P : Information Ω (Profile X)) : Set (Ω → Profile A → ℝ) :=
  {ν | ∃ σ : Ω → Profile X → Law (Profile A), G.Within (fun i s ↦ s i) P σ 0 ∧
    Regret.outcome P σ = ν}

/-- **(a), second half.** If `R(μ, ν) = 0` then every obedient outcome under `μ` is an obedient
outcome under `ν`, in every finite game. -/
theorem bceOutcomes_subset_of_cost_zero (P : Information Ω (Profile S))
    (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior) (h : cost P Q = 0)
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : Game I Ω A) :
    bceOutcomes G P ⊆ bceOutcomes G Q := by
  obtain ⟨C, hC⟩ := robust_transport P Q hprior
  rintro ν ⟨σ, hσ, rfl⟩
  let fa : Law (Profile A) := point fun i ↦ Classical.arbitrary (A i)
  obtain ⟨hout, hw⟩ := hC A G σ fa 0 hσ
  refine ⟨C.rule σ fa, ?_, funext fun ω ↦ funext fun a ↦ hout ω a⟩
  have : (0 : ℝ) + Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i) = 0 := by
    simpa using h
  rw [this] at hw
  exact hw

/-- Conversely, if every obedient outcome under `μ` is an obedient outcome under `ν` in every
finite game, then `R(μ, ν) = 0`. -/
theorem cost_zero_of_bceOutcomes_subset (P : Information Ω (Profile S))
    (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior)
    (h : ∀ (A : I → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : Game I Ω A),
      bceOutcomes G P ⊆ bceOutcomes G Q) : cost P Q = 0 := by
  refine le_antisymm ?_ (cost_nonneg_le_one P Q hprior).1
  refine csInf_le ⟨0, fun _ he ↦ he.1⟩ ⟨le_rfl, fun A _ _ G σ hσ ↦ ?_⟩
  obtain ⟨τ, hτ, hout⟩ := h A G ⟨σ, within_of_obedient G _ P σ hσ, rfl⟩
  exact ⟨τ, fun ω a ↦ congrFun (congrFun hout ω) a, hτ⟩

/-- **(f).** `d(μ, ν) = 0` if and only if `μ` and `ν` have the same obedient outcomes in every
finite game. -/
theorem symCost_eq_zero_iff (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) :
    symCost P Q = 0 ↔ ∀ (A : I → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
      (G : Game I Ω A), bceOutcomes G P = bceOutcomes G Q := by
  have n₁ := (cost_nonneg_le_one P Q hprior).1
  have n₂ := (cost_nonneg_le_one Q P hprior.symm).1
  constructor
  · intro h A _ _ G
    have h₁ : cost P Q = 0 := le_antisymm (h ▸ le_max_left _ _) n₁
    have h₂ : cost Q P = 0 := le_antisymm (h ▸ le_max_right _ _) n₂
    exact (bceOutcomes_subset_of_cost_zero P Q hprior h₁ G).antisymm
      (bceOutcomes_subset_of_cost_zero Q P hprior.symm h₂ G)
  · intro h
    have h₁ := cost_zero_of_bceOutcomes_subset P Q hprior fun A _ _ G ↦ (h A G).le
    have h₂ := cost_zero_of_bceOutcomes_subset Q P hprior.symm fun A _ _ G ↦ (h A G).ge
    simp [symCost, h₁, h₂]

end Properties

/-! ### (e) The cost is not convex in the source -/

namespace Properties.SourceExample
open Approx

/-- The target: one player who learns a fair binary state. -/
abbrev ν : Information Bool (Profile (UpperExample.Tgt Bool)) := UpperExample.target Bool

/-- The source that reveals the state with flipped labels. -/
def flipped : Information Bool (Profile (UpperExample.Tgt Bool)) where
  weight θ s := if s () = !θ then 1 / 2 else 0
  nonneg θ s := by split <;> norm_num
  total := by
    simp only [UpperExample.sum_unit_fun (X := Bool), Fintype.sum_bool]
    norm_num

/-- The equal mixture of `ν` and `flipped`: an uninformative signal. -/
def mixed : Information Bool (Profile (UpperExample.Tgt Bool)) :=
  mixInfo (1 / 2) (by norm_num) (by norm_num) ν flipped

theorem mixed_weight (θ : Bool) (s : Profile (UpperExample.Tgt Bool)) :
    mixed.weight θ s = 1 / 4 := by
  simp only [mixed, mixInfo, ν, UpperExample.target, flipped, Fintype.card_bool]
  cases θ <;> cases h : s () <;> simp [h] <;> norm_num

theorem prior_ν : ν.prior = fun _ ↦ 1 / 2 := by
  funext θ
  simp only [Information.prior, mass, ν, UpperExample.target, UpperExample.sum_unit_fun (X := Bool),
    Fintype.sum_bool, Fintype.card_bool]
  cases θ <;> norm_num

theorem prior_flipped : flipped.prior = fun _ ↦ 1 / 2 := by
  funext θ
  simp only [Information.prior, mass, flipped, UpperExample.sum_unit_fun (X := Bool),
    Fintype.sum_bool]
  cases θ <;> norm_num

theorem prior_mixed : mixed.prior = fun _ ↦ 1 / 2 := by
  funext θ
  simp only [Information.prior, mass, mixed_weight, UpperExample.sum_unit_fun (X := Bool),
    Fintype.sum_bool]
  norm_num

theorem cost_ν : cost ν ν = 0 := cost_self ν

theorem cost_flipped : cost flipped ν = 0 := by
  rw [cost_relabel (P := ν) (Q := ν) (P' := flipped) (Q' := ν) (Equiv.refl Bool)
    (fun _ ↦ ⟨not, not, Bool.not_not, Bool.not_not⟩) (fun _ ↦ Equiv.refl Bool) rfl
    (fun θ s ↦ ?_) (fun _ _ ↦ rfl)]
  · exact cost_self ν
  · simp only [flipped, ν, UpperExample.target, Equiv.refl_apply, Equiv.coe_fn_mk,
      Fintype.card_bool]
    by_cases h : s () <;> cases θ <;> simp [h]

theorem safe_obedient_mixed :
    (UpperExample.game Bool).Obedient (fun i s ↦ s i) mixed (fun _ _ ↦ point fun _ ↦ none) := by
  intro i r e
  cases i
  simp only [expected_point', UpperExample.utility_update, Fintype.sum_prod_type, mixed_weight,
    UpperExample.sum_unit_fun (X := Bool)]
  rcases e none with _ | θ
  · simp [UpperExample.game]
  · cases θ <;> cases r <;> simp [UpperExample.game] <;> norm_num

theorem cost_mixed : cost mixed ν = 1 / 2 := by
  have hpr : mixed.prior = ν.prior := by rw [prior_mixed, prior_ν]
  apply le_antisymm
  · obtain ⟨c, -, C, -, h⟩ := independent_market_bounds mixed ν hpr
    have h1 := (h 1 one_pos).2
    rw [marketCost_one _ _ hpr, UpperExample.maxCard_tgt, pow_one, Fintype.card_bool] at h1
    have hL : limitValue mixed ν ≤ 1 := by
      unfold limitValue; linarith [coverValue_nonneg (𝒞 := Compatible mixed ν)]
    have hL0 := limitValue_nonneg mixed ν
    norm_num at h1
    linarith
  · have hout : Regret.outcome mixed (fun _ _ ↦ point fun _ ↦ none) =
        Regret.outcome (UpperExample.source Bool) (UpperExample.safe Bool) := by
      funext θ a
      simp only [Regret.outcome, UpperExample.safe, ← sum_mul, mixed_weight,
        UpperExample.source, Fintype.card_bool]
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_unique]
      norm_num
    have h0 := UpperExample.approxMinimum_ge Bool 0 le_rfl
    rw [approxMinimum_zero, ← hout, Fintype.card_bool] at h0
    have := fixedMinimum_le_cost mixed ν hpr (UpperExample.game Bool) _ safe_obedient_mixed
    norm_num at h0
    linarith

/-- **(e), source.** The equal mixture of two sources that each cost zero costs `1/2`, so the
cost is not convex in the source. -/
theorem not_convex_source :
    cost ν ν = 0 ∧ cost flipped ν = 0 ∧
      mixed = mixInfo (1 / 2) (by norm_num) (by norm_num) ν flipped ∧
      cost mixed ν = 1 / 2 ∧
      (1 / 2 : ℝ) * cost ν ν + (1 - 1 / 2) * cost flipped ν < cost mixed ν := by
  refine ⟨cost_ν, cost_flipped, rfl, cost_mixed, ?_⟩
  rw [cost_ν, cost_flipped, cost_mixed]; norm_num

end Properties.SourceExample

end PrivateForecast
end
