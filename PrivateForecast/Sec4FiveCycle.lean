module

public import PrivateForecast.Sec4Network
public import PrivateForecast.Limit

/-!
# Example 4.6: five firms on a cycle

* `fiveCycle`: the cycle `0 ~ 1 ~ 2 ~ 3 ~ 4 ~ 0` as a `SimpleGraph (Fin 5)`.
* `fiveCycle_compatible_iff`: in the network model on the five-cycle, `𝒞(μ, ν)` is
  `fiveCycleIndep` (for every `α ∈ (1/2, 1)` and `ε ∈ (0, 1)`).
* `fiveCycle_limitValue`: `L(μ, ν) = 3/5`, and `fiveCycle_tendsto`: `R_n → 3/5`.
* `fiveCycle_tv`: with `α = 3/4`, `ε = 1/16`, `TV(μ, ν) = 189/16384`.
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
open QIS

namespace Network

/-- The five-cycle. -/
def fiveCycle : SimpleGraph (Fin 5) where
  Adj a b := b = a + 1 ∨ a = b + 1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel fiveCycle.Adj := fun a b ↦
  inferInstanceAs (Decidable (b = a + 1 ∨ a = b + 1))

theorem fiveCycle_hasEdge : ∃ u v, fiveCycle.Adj u v := ⟨0, 1, by decide⟩

theorem fiveCycle_indep_iff (J : Finset (Fin 5)) :
    (∀ u ∈ J, ∀ v ∈ J, ¬ fiveCycle.Adj u v) ↔ fiveCycleIndep J := by
  revert J
  decide

section General
variable (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)

/-- **Example 4.6.** On the five-cycle, `𝒞(μ, ν)` is the family of independent sets. -/
theorem fiveCycle_compatible_iff (J : Finset (Fin 5)) :
    Compatible (netSource α hα hα1) (netTarget α hα hα1 fiveCycle ε hε0 hε1 fiveCycle_hasEdge) J ↔
      fiveCycleIndep J := by
  rw [network_compatible_iff, fiveCycle_indep_iff]

/-- **Example 4.6.** `L(μ, ν) = 1 - 2/5 = 3/5`, for every `α ∈ (1/2, 1)` and `ε ∈ (0, 1)`. -/
theorem fiveCycle_limitValue :
    limitValue (netSource α hα hα1) (netTarget α hα hα1 fiveCycle ε hε0 hε1 fiveCycle_hasEdge) =
      3 / 5 := by
  unfold limitValue
  rw [show Compatible (netSource α hα hα1)
      (netTarget α hα hα1 fiveCycle ε hε0 hε1 fiveCycle_hasEdge) = fiveCycleIndep from
    funext fun J ↦ propext (fiveCycle_compatible_iff α hα hα1 ε hε0 hε1 J),
    coverValue_fiveCycle]
  norm_num

/-- **Example 4.6.** `R_n → 3/5`. -/
theorem fiveCycle_tendsto :
    Tendsto (marketCost (netSource α hα hα1)
      (netTarget α hα hα1 fiveCycle ε hε0 hε1 fiveCycle_hasEdge)) atTop (𝓝 (3 / 5)) := by
  have h := tendsto_marketCost (netSource α hα hα1)
    (netTarget α hα hα1 fiveCycle ε hε0 hε1 fiveCycle_hasEdge)
    (by
      funext θ
      rw [(netSource_binaryForecast α hα hα1).prior,
        (netTarget_binaryForecast α hα hα1 fiveCycle ε hε0 hε1 fiveCycle_hasEdge).prior])
  rwa [fiveCycle_limitValue] at h

end General

/-! ### The one-market total-variation distance -/

theorem margV_univ {V : Type} [Fintype V] [DecidableEq V] (f : (V → Bool) → ℝ) (y : V → Bool) :
    margV f univ y = f y := by
  unfold margV
  rw [Fintype.sum_eq_single y]
  · simp
  · intro t ht
    rw [if_neg]
    intro h
    exact ht (funext fun i ↦ h i (mem_univ i))

theorem shared_eq_prod {V : Type} [Fintype V] [DecidableEq V] (α : ℝ) (a b : V) (θ : Bool)
    (t : V → Bool) :
    shared α a b θ t =
      ∏ w, ∑ v, if ((w ≠ b → v = t w) ∧ (w = a → v = t b)) then Realization.acc α θ v else 0 := by
  rw [← margV_univ (shared α a b θ), margV_shared]
  simp

theorem sum_darts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V × V → ℝ) : ∑ d ∈ darts G, F d = ∑ a, ∑ b, if G.Adj a b then F (a, b) else 0 := by
  rw [darts, sum_filter, Fintype.sum_prod_type]

/-- Closed form of the shared-draw law: `S^{ab}_θ(t) = 1{t_a = t_b} ∏_{w ≠ b} acc(θ, t_w)`. -/
theorem shared_closed {V : Type} [Fintype V] [DecidableEq V] (α : ℝ) {a b : V} (hab : a ≠ b)
    (θ : Bool) (t : V → Bool) :
    shared α a b θ t =
      if t a = t b then ∏ w ∈ univ.erase b, Realization.acc α θ (t w) else 0 := by
  rw [shared_eq_prod, ← mul_prod_erase univ _ (mem_univ b)]
  have hb : (∑ v, if ((b ≠ b → v = t b) ∧ (b = a → v = t b)) then Realization.acc α θ v
      else 0) = 1 := by
    simp [Ne.symm hab, Realization.acc_add]
  rw [hb, one_mul]
  by_cases hab' : t a = t b
  · rw [if_pos hab']
    refine prod_congr rfl fun w hw ↦ ?_
    have hwb : w ≠ b := ne_of_mem_erase hw
    by_cases hwa : w = a
    · subst hwa
      rw [Fintype.sum_eq_single (t w)]
      · simp [hab']
      · intro v hv; simp [hv, hwb]
    · simp [hwa, hwb]
  · rw [if_neg hab']
    refine prod_eq_zero (mem_erase.mpr ⟨hab, mem_univ a⟩) ?_
    refine sum_eq_zero fun v _ ↦ ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hab' ((h1 hab).symm.trans (h2 rfl))

/-- `S^{ab} = S^{ba}`: averaging over darts is the same as averaging over edges. -/
theorem shared_comm {V : Type} [Fintype V] [DecidableEq V] (α : ℝ) {a b : V} (hab : a ≠ b)
    (θ : Bool) (t : V → Bool) : shared α a b θ t = shared α b a θ t := by
  rw [shared_closed α hab, shared_closed α hab.symm]
  by_cases h : t a = t b
  · rw [if_pos h, if_pos h.symm,
      ← mul_prod_erase (univ.erase b) _ (mem_erase.mpr ⟨hab, mem_univ a⟩),
      ← mul_prod_erase (univ.erase a) _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), h,
      erase_right_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem darts_fiveCycle_card : (darts fiveCycle).card = 10 := by decide

/-! Rational versions, evaluated by the kernel. -/

/-- `acc(θ, b)` with `α = 3/4`, over `ℚ`. -/
def qacc (θ b : Bool) : ℚ := if b = θ then 3 / 4 else 1 / 4
/-- `P_θ(t)` with `α = 3/4`, over `ℚ`. -/
def qind (θ : Bool) (t : Fin 5 → Bool) : ℚ := ∏ w, qacc θ (t w)
/-- `S^{ab}_θ(t)` with `α = 3/4`, over `ℚ`. -/
def qsh (a b : Fin 5) (θ : Bool) (t : Fin 5 → Bool) : ℚ :=
  if t a = t b then ∏ w ∈ univ.erase b, qacc θ (t w) else 0
/-- Adjacency in the five-cycle, as a `Bool`. -/
def qadj (a b : Fin 5) : Bool := decide (b = a + 1 ∨ a = b + 1)
/-- The averaged shared-draw law on the five-cycle, over `ℚ`. -/
def qavg (θ : Bool) (t : Fin 5 → Bool) : ℚ := (∑ a, ∑ b, if qadj a b then qsh a b θ t else 0) / 10

theorem q_tv : (∑ θ : Bool, ∑ t : Fin 5 → Bool,
    |qind θ t / 2 - ((1 - 1 / 16) * qind θ t + 1 / 16 * qavg θ t) / 2|) / 2 = 189 / 16384 := by
  decide +kernel

theorem acc_cast (θ b : Bool) : Realization.acc (3 / 4) θ b = ((qacc θ b : ℚ) : ℝ) := by
  unfold Realization.acc qacc; split_ifs <;> norm_num

theorem indep_cast (θ : Bool) (t : Fin 5 → Bool) : indep (3 / 4) θ t = ((qind θ t : ℚ) : ℝ) := by
  simp [indep, qind, acc_cast]

theorem avgShared_cast (θ : Bool) (t : Fin 5 → Bool) :
    avgShared (3 / 4) fiveCycle θ t = ((qavg θ t : ℚ) : ℝ) := by
  unfold avgShared qavg
  rw [sum_darts, darts_fiveCycle_card]
  push_cast
  congr 1
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  have hq : (qadj a b = true) ↔ fiveCycle.Adj a b := by simp [qadj, fiveCycle]
  by_cases h : fiveCycle.Adj a b
  · rw [if_pos h, if_pos (hq.mpr h), shared_closed _ h.ne, qsh]
    split_ifs <;> simp [acc_cast]
  · rw [if_neg h, if_neg (fun h' ↦ h (hq.mp h'))]
    simp

/-- **Example 4.6.** With `α = 3/4` and `ε = 1/16`, the one-market laws on the five-cycle are at
total-variation distance `189/16384`. -/
theorem fiveCycle_tv :
    tv (fun x : Bool × (Fin 5 → Bool) ↦
        (netSource (3 / 4) (by norm_num) (by norm_num)).weight x.1 x.2)
      (fun x ↦ (netTarget (3 / 4) (by norm_num) (by norm_num) fiveCycle (1 / 16) (by norm_num)
        (by norm_num) fiveCycle_hasEdge).weight x.1 x.2) = 189 / 16384 := by
  have h := congrArg (fun q : ℚ ↦ (q : ℝ)) q_tv
  simp only [Rat.cast_div, Rat.cast_sum, Rat.cast_abs, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_one] at h
  unfold tv
  rw [Fintype.sum_prod_type]
  simp only [netSource, netTarget, indep_cast, avgShared_cast]
  convert h using 1
