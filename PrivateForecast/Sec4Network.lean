module

public import PrivateForecast.Sec4Rigidity
public import PrivateForecast.Realization

/-!
# A network of shared forecasts (Section 4.3, Proposition 4.5)

Players are the vertices of a finite simple graph `G` with at least one edge.

* `netSource α`: `μ(θ, s) = ½ P_θ(s)`, conditionally independent forecasts of accuracy `α`.
* `netTarget α G ε`: `ν(θ, t) = ½ ((1 - ε) P_θ(t) + ε · avg_{(a,b) dart} S^{ab}_θ(t))`, where
  `S^{ab}_θ` is the law of `m` independent forecasts in which `b`'s forecast is replaced by `a`'s
  (one common draw for the endpoints of the edge `{a, b}`). Averaging over the `2|E_G|` darts
  is the same as averaging over the `|E_G|` edges, since `S^{ab} = S^{ba}` (`shared_comm` in
  `Sec4FiveCycle.lean`).

Main results:
* `netSource_pos`, `netTarget_pos`: full support.
* `netSource_binaryForecast`, `netTarget_binaryForecast`: binary forecasting structures with
  accuracy `α` (so unchanged marginals).
* `network_compatible_iff`: **Proposition 4.5 (compatibility part)**: `J` is compatible iff no
  two members of `J` are adjacent (`network_compatible_iff_isIndepSet`: iff `J` is an
  independent set of `G`).
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

namespace Network
open Realization (acc acc_add)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `P_θ(x) = ∏_w acc(θ, x_w)`. -/
def indep (α : ℝ) (θ : Bool) (x : V → Bool) : ℝ := ∏ w, acc α θ (x w)

/-- Replace the forecast of `b` by the forecast of `a`. -/
def cp (a b : V) (x : V → Bool) : V → Bool := fun w ↦ if w = b then x a else x w

/-- `S^{ab}_θ(t)`: law of the forecasts when `a` and `b` share one draw (pushforward of `P_θ`
under `cp a b`). -/
def shared (α : ℝ) (a b : V) (θ : Bool) (t : V → Bool) : ℝ :=
  ∑ x, if cp a b x = t then indep α θ x else 0

/-- The marginal on `J` of a function on profiles, evaluated at `y|_J`. -/
def margV (f : (V → Bool) → ℝ) (J : Finset V) (y : V → Bool) : ℝ :=
  ∑ t, if (∀ i ∈ J, t i = y i) then f t else 0

/-- `∏_{w ∈ J} acc(θ, y_w)`, written as a product over all `w`. -/
def projV (α : ℝ) (θ : Bool) (J : Finset V) (y : V → Bool) : ℝ :=
  ∏ w, if w ∈ J then acc α θ (y w) else 1

theorem acc_pos {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (θ b : Bool) : 0 < acc α θ b := by
  unfold acc; split_ifs <;> linarith

theorem acc_nonneg {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (θ b : Bool) : 0 ≤ acc α θ b :=
  (acc_pos hα hα1 θ b).le

theorem indep_pos {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (θ : Bool) (x : V → Bool) :
    0 < indep α θ x :=
  prod_pos fun w _ ↦ acc_pos hα hα1 θ _

theorem shared_nonneg {α : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (a b : V) (θ : Bool)
    (t : V → Bool) : 0 ≤ shared α a b θ t :=
  sum_nonneg fun x _ ↦ by split_ifs <;> first | exact (indep_pos hα hα1 θ x).le | exact le_refl 0

/-- The basic product formula: a coordinatewise constraint on an independent profile. -/
theorem sum_indep_boole (α : ℝ) (θ : Bool) (C : V → Bool → Prop) [∀ w, DecidablePred (C w)] :
    ∑ x : V → Bool, (if ∀ w, C w (x w) then indep α θ x else 0) =
      ∏ w, ∑ v, if C w v then acc α θ v else 0 := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.prod_ite_zero]
  rfl

theorem sum_indep (α : ℝ) (θ : Bool) : ∑ x : V → Bool, indep α θ x = 1 := by
  have := sum_indep_boole (V := V) α θ (fun _ _ ↦ True)
  simp only [implies_true, ite_true, Fintype.sum_bool, acc_add, prod_const_one] at this
  exact this

theorem sum_shared (α : ℝ) (a b : V) (θ : Bool) : ∑ t, shared α a b θ t = 1 := by
  unfold shared
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  exact sum_indep α θ

theorem margV_indep (α : ℝ) (θ : Bool) (J : Finset V) (y : V → Bool) :
    margV (indep α θ) J y = projV α θ J y := by
  have h := sum_indep_boole α θ (fun w v ↦ w ∈ J → v = y w)
  have e : ∀ x : V → Bool, (∀ w, w ∈ J → x w = y w) ↔ (∀ i ∈ J, x i = y i) := fun _ ↦ Iff.rfl
  unfold margV projV
  rw [show (∑ t : V → Bool, if (∀ i ∈ J, t i = y i) then indep α θ t else 0) =
    ∑ x : V → Bool, if (∀ w, w ∈ J → x w = y w) then indep α θ x else 0 from
    sum_congr rfl fun x _ ↦ by congr 1, h]
  refine prod_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ J
  · simp [hw]
  · simp [hw, acc_add]

/-- The coordinatewise form of the event `(cp a b x)|_J = y|_J`. -/
theorem cp_agree_iff (a b : V) (J : Finset V) (x y : V → Bool) :
    (∀ i ∈ J, cp a b x i = y i) ↔
      ∀ w, (w ≠ b → w ∈ J → x w = y w) ∧ (w = a → b ∈ J → x w = y b) := by
  constructor
  · intro h w
    refine ⟨fun hwb hwJ ↦ ?_, fun hwa hbJ ↦ ?_⟩
    · have := h w hwJ; simpa [cp, hwb] using this
    · subst hwa; have := h b hbJ; simpa [cp] using this
  · intro h i hi
    by_cases hib : i = b
    · subst hib; simpa [cp] using (h a).2 rfl hi
    · simpa [cp, hib] using (h i).1 hib hi

/-- The marginal of `S^{ab}_θ` on `J`, as a product over coordinates. -/
theorem margV_shared (α : ℝ) (a b : V) (θ : Bool) (J : Finset V) (y : V → Bool) :
    margV (shared α a b θ) J y =
      ∏ w, ∑ v, if ((w ≠ b → w ∈ J → v = y w) ∧ (w = a → b ∈ J → v = y b)) then acc α θ v
        else 0 := by
  rw [← sum_indep_boole]
  unfold margV shared
  have e : ∀ t, (if (∀ i ∈ J, t i = y i) then ∑ x, (if cp a b x = t then indep α θ x else 0)
      else 0) = ∑ x, if cp a b x = t then
        (if (∀ i ∈ J, cp a b x i = y i) then indep α θ x else 0) else 0 := by
    intro t
    split_ifs with ht
    · refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : cp a b x = t
      · subst hx; rw [if_pos rfl, if_pos rfl, if_pos ht]
      · simp [hx]
    · refine (sum_eq_zero fun x _ ↦ ?_).symm
      by_cases hx : cp a b x = t
      · subst hx; simp [ht]
      · simp [hx]
  simp_rw [e]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  refine sum_congr rfl fun x _ ↦ ?_
  exact if_congr (cp_agree_iff a b J x y) rfl rfl

/-- If not both `a` and `b` belong to `J`, the forecasts of `J` are independent with accuracy
`α` under `S^{ab}_θ`. -/
theorem margV_shared_of_not (α : ℝ) {a b : V} (hab : a ≠ b) (θ : Bool) {J : Finset V}
    (hJ : ¬ (a ∈ J ∧ b ∈ J)) (y : V → Bool) :
    margV (shared α a b θ) J y = projV α θ J y := by
  rw [margV_shared, projV]
  by_cases hbJ : b ∈ J
  · have haJ : a ∉ J := fun h ↦ hJ ⟨h, hbJ⟩
    rw [← Equiv.prod_comp (Equiv.swap a b)]
    refine prod_congr rfl fun w _ ↦ ?_
    by_cases hwa : w = a
    · rw [hwa, Equiv.swap_apply_left]
      simp [hab, Ne.symm hab, haJ, hbJ, acc_add]
    by_cases hwb : w = b
    · rw [hwb, Equiv.swap_apply_right]
      simp [hab, Ne.symm hab, haJ, hbJ]
    · rw [Equiv.swap_apply_of_ne_of_ne hwa hwb]
      by_cases hwJ : w ∈ J
      · simp [hwa, hwb, hwJ]
      · simp [hwa, hwb, hwJ, acc_add]
  · refine prod_congr rfl fun w _ ↦ ?_
    by_cases hwJ : w ∈ J
    · have hwb : w ≠ b := fun h ↦ hbJ (h ▸ hwJ)
      simp [hwb, hwJ, hbJ]
    · simp [hwJ, hbJ, acc_add]

/-- On the pair `{a, b}`, both forecasts are correct with probability `α` under `S^{ab}_θ`. -/
theorem margV_shared_pair (α : ℝ) {a b : V} (hab : a ≠ b) (θ : Bool) :
    margV (shared α a b θ) {a, b} (fun _ ↦ θ) = α := by
  rw [margV_shared]
  have : ∀ w, (∑ v, if ((w ≠ b → w ∈ ({a, b} : Finset V) → v = θ) ∧
      (w = a → b ∈ ({a, b} : Finset V) → v = θ)) then acc α θ v else 0) =
      if w = a then α else 1 := by
    intro w
    by_cases hwa : w = a
    · subst hwa; simp [hab, acc]
    by_cases hwb : w = b
    · subst hwb; simp [hwa, acc_add]
    · simp [hwa, hwb, acc_add]
  simp_rw [this]
  simp

theorem margV_linear (f g : (V → Bool) → ℝ) (c d : ℝ) (J : Finset V) (y : V → Bool) :
    margV (fun t ↦ (c * f t + d * g t) / 2) J y = (c * margV f J y + d * margV g J y) / 2 := by
  unfold margV
  rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp

theorem margV_sum {ι : Type} (s : Finset ι) (f : ι → (V → Bool) → ℝ) (c : ℝ) (J : Finset V)
    (y : V → Bool) :
    margV (fun t ↦ (∑ i ∈ s, f i t) / c) J y = (∑ i ∈ s, margV (f i) J y) / c := by
  unfold margV
  calc (∑ x : V → Bool, if (∀ i ∈ J, x i = y i) then (∑ i ∈ s, f i x) / c else 0)
      = ∑ x : V → Bool, ∑ i ∈ s, (if (∀ i ∈ J, x i = y i) then f i x else 0) / c :=
        sum_congr rfl fun x _ ↦ by split_ifs <;> simp [sum_div]
    _ = _ := by
        rw [sum_comm, sum_div]
        exact sum_congr rfl fun i _ ↦ by rw [sum_div]

section Model
variable (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) (G : SimpleGraph V) [DecidableRel G.Adj]
  (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hE : ∃ u v, G.Adj u v)

/-- Ordered adjacent pairs (each edge appears twice). -/
def darts : Finset (V × V) := univ.filter fun p ↦ G.Adj p.1 p.2

theorem darts_card_pos (hE : ∃ u v, G.Adj u v) : 0 < (darts G).card := by
  obtain ⟨u, v, h⟩ := hE
  exact card_pos.mpr ⟨(u, v), by simp [darts, h]⟩

/-- The shared-draw law averaged over the selected edge. -/
def avgShared (θ : Bool) (t : V → Bool) : ℝ :=
  (∑ d ∈ darts G, shared α d.1 d.2 θ t) / (darts G).card

theorem sum_avgShared (hE : ∃ u v, G.Adj u v) (θ : Bool) : ∑ t, avgShared α G θ t = 1 := by
  unfold avgShared
  rw [← sum_div, sum_comm]
  simp only [sum_shared, sum_const, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast (darts_card_pos G hE).ne')

/-- The source structure of the network model: independent forecasts of accuracy `α`. -/
def netSource : Information Bool (V → Bool) where
  weight θ s := indep α θ s / 2
  nonneg θ s := div_nonneg (indep_pos hα hα1 θ s).le (by norm_num)
  total := by simp [← sum_div, sum_indep]

/-- The target structure of the network model. -/
def netTarget : Information Bool (V → Bool) where
  weight θ t := ((1 - ε) * indep α θ t + ε * avgShared α G θ t) / 2
  nonneg θ t := by
    have h1 := indep_pos hα hα1 θ t
    have h2 : 0 ≤ avgShared α G θ t :=
      div_nonneg (sum_nonneg fun d _ ↦ shared_nonneg hα hα1 _ _ θ t) (Nat.cast_nonneg _)
    have : 0 ≤ (1 - ε) * indep α θ t := mul_nonneg (by linarith) h1.le
    positivity
  total := by
    simp only [← sum_div, sum_add_distrib, ← mul_sum, sum_indep, sum_avgShared α G hE]
    simp
    ring

theorem netSource_pos (θ : Bool) (s : V → Bool) : 0 < (netSource α hα hα1).weight θ s :=
  div_pos (indep_pos hα hα1 θ s) (by norm_num)

/-- **Section 4.3.** The target structure has full support. -/
theorem netTarget_pos (θ : Bool) (t : V → Bool) :
    0 < (netTarget α hα hα1 G ε hε0 hε1 hE).weight θ t := by
  have h1 := indep_pos hα hα1 θ t
  have h2 : 0 ≤ avgShared α G θ t :=
    div_nonneg (sum_nonneg fun d _ ↦ shared_nonneg hα hα1 _ _ θ t) (Nat.cast_nonneg _)
  have : 0 < (1 - ε) * indep α θ t := mul_pos (by linarith) h1
  show 0 < ((1 - ε) * indep α θ t + ε * avgShared α G θ t) / 2
  have : 0 ≤ ε * avgShared α G θ t := mul_nonneg hε0.le h2
  positivity

theorem margAt_eq_margV (P : Information Bool (V → Bool)) (J : Finset V) (θ : Bool)
    (s : V → Bool) : margAt P J θ s = margV (P.weight θ) J s := by
  rw [margAt_eq_sum_ite]; rfl

theorem margV_source (θ : Bool) (J : Finset V) (y : V → Bool) :
    margV ((netSource α hα hα1).weight θ) J y = projV α θ J y / 2 := by
  have := margV_linear (indep α θ) (indep α θ) 1 0 J y
  simp only [one_mul, zero_mul, add_zero] at this
  exact this.trans (by rw [margV_indep])

theorem margV_target (θ : Bool) (J : Finset V) (y : V → Bool) :
    margV ((netTarget α hα hα1 G ε hε0 hε1 hE).weight θ) J y =
      ((1 - ε) * projV α θ J y +
        ε * ((∑ d ∈ darts G, margV (shared α d.1 d.2 θ) J y) / (darts G).card)) / 2 := by
  have := margV_linear (indep α θ) (avgShared α G θ) (1 - ε) ε J y
  rw [show (netTarget α hα hα1 G ε hε0 hε1 hE).weight θ =
    fun t ↦ ((1 - ε) * indep α θ t + ε * avgShared α G θ t) / 2 from rfl, this, margV_indep]
  unfold avgShared
  rw [margV_sum]

/-- If `J` contains no edge, the `(θ, t_J)` law under `ν` is the `(θ, s_J)` law under `μ`. -/
theorem margV_target_of_indep {J : Finset V} (hJ : ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v) (θ : Bool)
    (y : V → Bool) :
    margV ((netTarget α hα hα1 G ε hε0 hε1 hE).weight θ) J y =
      margV ((netSource α hα hα1).weight θ) J y := by
  rw [margV_target, margV_source]
  have : ∀ d ∈ darts G, margV (shared α d.1 d.2 θ) J y = projV α θ J y := by
    intro d hd
    have hadj : G.Adj d.1 d.2 := (mem_filter.mp hd).2
    exact margV_shared_of_not α hadj.ne θ (fun ⟨h1, h2⟩ ↦ hJ _ h1 _ h2 hadj) y
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast (darts_card_pos G hE).ne' : ((darts G).card : ℝ) ≠ 0)]
  ring

theorem netSource_playerAccuracy (i : V) : PlayerAccuracy (netSource α hα hα1) i α := by
  intro θ
  have h := margV_source α hα hα1 θ {i} (fun _ ↦ θ)
  have hp : (netSource (V := V) α hα hα1).prior θ = 1 / 2 := by
    simp [Information.prior, mass, netSource, ← sum_div, sum_indep]
  rw [hp]
  unfold margV at h
  simp only [mem_singleton, forall_eq] at h
  rw [h]
  simp [projV, acc]
  ring

theorem netTarget_prior (θ : Bool) : (netTarget α hα hα1 G ε hε0 hε1 hE).prior θ = 1 / 2 := by
  simp only [Information.prior, mass, netTarget, ← sum_div, sum_add_distrib, ← mul_sum,
    sum_indep, sum_avgShared α G hE]
  ring

theorem netTarget_playerAccuracy (i : V) :
    PlayerAccuracy (netTarget α hα hα1 G ε hε0 hε1 hE) i α := by
  intro θ
  have h := margV_target_of_indep α hα hα1 G ε hε0 hε1 hE (J := {i})
    (fun u hu v hv ↦ by
      rw [mem_singleton] at hu hv; subst hu; subst hv; exact G.irrefl) θ (fun _ ↦ θ)
  rw [margV_source] at h
  rw [netTarget_prior]
  unfold margV at h
  simp only [mem_singleton, forall_eq] at h
  rw [h]
  simp [projV, acc]
  ring

/-- **Section 4.3.** `μ` is a binary forecasting structure with accuracy `α`. -/
theorem netSource_binaryForecast : BinaryForecast (netSource (V := V) α hα hα1) α :=
  ⟨hα, hα1, fun θ ↦ by simp [Information.prior, mass, netSource, ← sum_div, sum_indep],
    netSource_playerAccuracy α hα hα1⟩

/-- **Section 4.3.** `ν` is a binary forecasting structure with accuracy `α` (so the pair has
unchanged marginals). -/
theorem netTarget_binaryForecast : BinaryForecast (netTarget α hα hα1 G ε hε0 hε1 hE) α :=
  ⟨hα, hα1, netTarget_prior α hα hα1 G ε hε0 hε1 hE,
    netTarget_playerAccuracy α hα hα1 G ε hε0 hε1 hE⟩

/-- On an edge `{u, v}`, the probability that both forecasts are correct is strictly larger
under `ν` than under `μ` (positive conditional covariance). -/
theorem margV_target_edge_gt {u v : V} (huv : G.Adj u v) (θ : Bool) :
    margV ((netSource α hα hα1).weight θ) {u, v} (fun _ ↦ θ) <
      margV ((netTarget α hα hα1 G ε hε0 hε1 hE).weight θ) {u, v} (fun _ ↦ θ) := by
  rw [margV_target, margV_source]
  have hne := huv.ne
  have hproj : projV α θ {u, v} (fun _ ↦ θ) = α * α := by
    unfold projV
    rw [Finset.prod_ite_mem, univ_inter, prod_pair hne]
    simp [acc]
  rw [hproj]
  have hα2 : α * α < α := by nlinarith
  -- every dart gives at least `α²`, the dart `(u, v)` gives `α`
  have hge : ∀ d ∈ darts G, α * α ≤ margV (shared α d.1 d.2 θ) {u, v} (fun _ ↦ θ) := by
    intro d hd
    have hadj : G.Adj d.1 d.2 := (mem_filter.mp hd).2
    by_cases hboth : d.1 ∈ ({u, v} : Finset V) ∧ d.2 ∈ ({u, v} : Finset V)
    · have hJ : ({d.1, d.2} : Finset V) = {u, v} := by
        refine eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rw [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hboth.1
          · exact hboth.2
        · rw [card_pair hne, card_pair hadj.ne]
      rw [← hJ, margV_shared_pair α hadj.ne θ]
      exact hα2.le
    · rw [margV_shared_of_not α hadj.ne θ hboth, hproj]
  have hd : (u, v) ∈ darts G := by simp [darts, huv]
  have hgt : α * α < margV (shared α u v θ) {u, v} (fun _ ↦ θ) := by
    rw [margV_shared_pair α hne θ]; exact hα2
  have hsum : ((darts G).card : ℝ) * (α * α) <
      ∑ d ∈ darts G, margV (shared α d.1 d.2 θ) {u, v} (fun _ ↦ θ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum hge ⟨(u, v), hd, hgt⟩
  have hc : (0 : ℝ) < (darts G).card := by exact_mod_cast darts_card_pos G hE
  have : α * α < (∑ d ∈ darts G, margV (shared α d.1 d.2 θ) {u, v} (fun _ ↦ θ)) /
      (darts G).card := by
    rw [lt_div_iff₀ hc]; linarith
  nlinarith

/-- **Proposition 4.5 (compatibility).** In the network model, `J` is compatible iff no two
members of `J` are adjacent. -/
theorem network_compatible_iff (J : Finset V) :
    Compatible (netSource α hα hα1) (netTarget α hα hα1 G ε hε0 hε1 hE) J ↔
      ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v := by
  constructor
  · intro hc u hu v hv huv
    have hc' : Compatible (netSource α hα hα1) (netTarget α hα hα1 G ε hε0 hε1 hE) {u, v} := by
      obtain ⟨C, g, hg⟩ := hc
      refine ⟨C, g, fun i hi ↦ hg i ?_⟩
      rw [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    have h := (compatible_iff_margAt_eq (netSource_binaryForecast α hα hα1)
      (netTarget_binaryForecast α hα hα1 G ε hε0 hε1 hE) _).mp hc' true (fun _ ↦ true)
    rw [margAt_eq_margV, margAt_eq_margV] at h
    exact (margV_target_edge_gt α hα hα1 G ε hε0 hε1 hE huv true).ne h
  · intro hJ
    refine compatible_of_margAt_eq _ _ J fun θ s ↦ ?_
    rw [margAt_eq_margV, margAt_eq_margV]
    exact (margV_target_of_indep α hα hα1 G ε hε0 hε1 hE hJ θ s).symm

/-- **Proposition 4.5 (compatibility).** `𝒞(μ, ν)` is the family of independent sets of `G`. -/
theorem network_compatible_iff_isIndepSet (J : Finset V) :
    Compatible (netSource α hα hα1) (netTarget α hα hα1 G ε hε0 hε1 hE) J ↔
      G.IsIndepSet (J : Set V) := by
  rw [network_compatible_iff]
  constructor
  · intro h u hu v hv _
    exact h u hu v hv
  · intro h u hu v hv huv
    exact h hu hv huv.ne huv

end Model
end Network
end PrivateForecast
