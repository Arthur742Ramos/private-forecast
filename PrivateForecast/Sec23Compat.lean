module

public import PrivateForecast.Corollaries
public import PrivateForecast.Limit

/-!
# Section 3.1: compatible singletons; Theorem 3.2: `R_n < L`

* `ownLaw Q i`: the law of `(θ, t_i)` under `ν`; `IsGarbling P Q i`: player `i`'s target
  experiment is a garbling of its source experiment (`ν(θ, t_i) = ∑_s μ(θ, s) g_i(t_i | s_i)`).
* `compatible_singleton_iff`: `{i}` is compatible iff `IsGarbling P Q i`.
* `compatible_singleton_of_map` / `compatible_singleton_of_ownLaw_eq` /
  `compatible_singletons_of_ownLaw_eq`: every singleton is compatible when each player's own
  state–signal experiment is the same under `μ` and `ν`.
* (The family `𝒞` contains `∅` and is downward closed: `compatible_empty`, `compatible_mono`.)
* `compatible_univ_of_subsingleton`, `limitValue_eq_zero_of_maxCard_le_one`: if every target
  alphabet is a singleton (`K = 1`), the grand coalition is compatible and `L = 0`.
* `marketCost_lt_limitValue`: **Theorem 3.2 add-on**, `R_n < L` for every `n` whenever `L > 0`.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

section Garbling
open scoped Classical
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

/-- The law of `(θ, t_i)` under `ν`. -/
def ownLaw (Q : Information Ω (Profile T)) (i : I) (ω : Ω) (z : T i) : ℝ :=
  ∑ t, if t i = z then Q.weight ω t else 0

/-- Player `i`'s target experiment `(θ, t_i)` is a garbling of its source experiment `(θ, s_i)`
by a private kernel. -/
def IsGarbling (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (i : I) : Prop :=
  ∃ g : S i → Law (T i), ∀ ω z, ownLaw Q i ω z = ∑ s, P.weight ω s * g (s i) z

theorem sum_fiber (i : I) (h : Profile T → ℝ) :
    ∑ t, h t = ∑ z : T i, ∑ t : Profile T, if t i = z then h t else 0 := by
  classical
  rw [Finset.sum_comm]
  simp

variable (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

theorem rows_apply_own (C : Coupling P Q) (i : I) (r : S i) (z : T i) (ω : Ω) (s : Profile S) :
    C.rows (fun s ↦ s i) (fun t ↦ t i) r z (ω, s) =
      if s i = r then ∑ t, if t i = z then C.weight ω s t else 0 else 0 := by
  classical
  unfold Coupling.rows
  by_cases h : s i = r <;> simp [h]

/-- **Compatible singletons.** `{i}` is compatible iff the law of `(θ, t_i)` under `ν` is a
garbling of the law of `(θ, s_i)` under `μ` by a private kernel. -/
theorem compatible_singleton_iff (i : I) : Compatible P Q {i} ↔ IsGarbling P Q i := by
  classical
  constructor
  · rintro ⟨C, g, hg⟩
    have h0 := hg i (mem_singleton_self i)
    refine ⟨g i, fun ω z ↦ ?_⟩
    have hrow : ∀ s : Profile S, (∑ t, if t i = z then C.weight ω s t else 0) =
        P.weight ω s * g i (s i) z := by
      intro s
      have := rows_eq_of_distance_zero _ _ h0 (s i) z (ω, s)
      rw [C.old_rows] at this
      rw [rows_apply_own] at this
      simp only [ite_true] at this
      rw [this, mul_comm]
    unfold ownLaw
    simp_rw [← hrow, ← C.right]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_comm]
  · rintro ⟨g, hg⟩
    set q := ownLaw Q i with hq
    have hq0 : ∀ ω z, 0 ≤ q ω z := fun ω z ↦ by
      simp only [hq, ownLaw]
      exact Finset.sum_nonneg fun t _ ↦ by split_ifs; exacts [Q.nonneg _ _, le_rfl]
    -- a null fiber of `q` carries no source mass
    have hnull : ∀ ω z s, q ω z = 0 → P.weight ω s * g (s i) z = 0 := by
      intro ω z s hz
      rw [hg] at hz
      exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
        mul_nonneg (P.nonneg _ _) ((g _).nonneg _)).mp hz s (mem_univ s)
    have hnullQ : ∀ ω t, q ω (t i) = 0 → Q.weight ω t = 0 := by
      intro ω t hz
      have : Q.weight ω t ≤ q ω (t i) := by
        simp only [hq, ownLaw]
        refine le_trans (le_of_eq (by simp)) (Finset.single_le_sum (f := fun t' : Profile T ↦
          if t' i = t i then Q.weight ω t' else 0) (fun t' _ ↦ by
            split_ifs; exacts [Q.nonneg _ _, le_rfl]) (mem_univ t))
      linarith [Q.nonneg ω t]
    -- `P(ω,s) g(z|s_i) q/q = P(ω,s) g(z|s_i)`
    have hcancel : ∀ ω s z, P.weight ω s * g (s i) z * (q ω z / q ω z) =
        P.weight ω s * g (s i) z := by
      intro ω s z
      by_cases hz : q ω z = 0
      · rw [hnull ω z s hz, zero_mul]
      · rw [div_self hz, mul_one]
    have hfib : ∀ ω s z, (∑ t, if t i = z then
        P.weight ω s * g (s i) (t i) * Q.weight ω t / q ω (t i) else 0) =
        P.weight ω s * g (s i) z := by
      intro ω s z
      have : ∀ t : Profile T, (if t i = z then
          P.weight ω s * g (s i) (t i) * Q.weight ω t / q ω (t i) else 0) =
          P.weight ω s * g (s i) z / q ω z * (if t i = z then Q.weight ω t else 0) := by
        intro t
        split_ifs with h
        · rw [h]; ring
        · ring
      simp_rw [this]
      rw [← Finset.mul_sum]
      rw [show (∑ t : Profile T, if t i = z then Q.weight ω t else 0) = q ω z from rfl]
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact hcancel ω s z
    let C : Coupling P Q :=
      { weight := fun ω s t ↦ P.weight ω s * g (s i) (t i) * Q.weight ω t / q ω (t i)
        nonneg := fun ω s t ↦ div_nonneg (mul_nonneg (mul_nonneg (P.nonneg _ _)
          ((g _).nonneg _)) (Q.nonneg _ _)) (hq0 _ _)
        left := fun ω s ↦ by
          rw [sum_fiber i]
          simp_rw [hfib ω s]
          rw [← Finset.mul_sum]
          have := (g (s i)).sum_one
          simp only [mass] at this
          rw [this, mul_one]
        right := fun ω t ↦ by
          have : ∀ s, P.weight ω s * g (s i) (t i) * Q.weight ω t / q ω (t i) =
              P.weight ω s * g (s i) (t i) * (Q.weight ω t / q ω (t i)) := fun s ↦ by ring
          simp_rw [this]
          rw [← Finset.sum_mul, ← hg]
          by_cases hz : q ω (t i) = 0
          · rw [hnullQ ω t hz]; simp
          · change q ω (t i) * _ = _
            field_simp }
    have hT : Nonempty (Profile T) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := Q.total
      simp [Finset.univ_eq_empty] at this
    obtain ⟨t₀⟩ := hT
    refine ⟨C, fun j ↦ if h : j = i then by subst h; exact g else fun _ ↦ point (t₀ j),
      fun j hj ↦ ?_⟩
    rw [mem_singleton] at hj
    subst hj
    simp only [dite_true]
    change Rows.distance _ _ = 0
    unfold Rows.distance
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    have : C.rows (fun s ↦ s j) (fun t ↦ t j) r z =
        fun x ↦ g r z * Rows.old (C.rows (fun s ↦ s j) (fun t ↦ t j)) r x := by
      funext x
      obtain ⟨ω, s⟩ := x
      rw [C.old_rows, rows_apply_own]
      by_cases h : s j = r
      · simp only [h, ite_true]
        subst h
        rw [mul_comm]
        exact hfib ω s z
      · simp [h]
    rw [this]
    simp [tv]

/-- A deterministic relabelling `f` of player `i`'s source signal that reproduces its target
experiment makes `{i}` compatible. -/
theorem compatible_singleton_of_map (i : I) (f : S i → T i)
    (h : ∀ ω z, ownLaw Q i ω z = ∑ s, if f (s i) = z then P.weight ω s else 0) :
    Compatible P Q {i} := by
  classical
  refine (compatible_singleton_iff P Q i).mpr ⟨fun r ↦ point (f r), fun ω z ↦ ?_⟩
  rw [h]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change _ = P.weight ω s * (if f (s i) = z then 1 else 0)
  split_ifs <;> simp

end Garbling

section SameSignals
open scoped Classical
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S : I → Type} [∀ i, Fintype (S i)]

/-- **Same own experiment.** If player `i`'s state–signal law is the same under `μ` and `ν`, then
`{i}` is compatible. -/
theorem compatible_singleton_of_ownLaw_eq (P Q : Information Ω (Profile S)) (i : I)
    (h : ∀ ω z, ownLaw P i ω z = ownLaw Q i ω z) : Compatible P Q {i} := by
  classical
  refine compatible_singleton_of_map P Q i id fun ω z ↦ ?_
  rw [← h]
  unfold ownLaw
  rfl

/-- In particular every singleton is compatible when each player's own experiment is the same
under `μ` and `ν`. -/
theorem compatible_singletons_of_ownLaw_eq (P Q : Information Ω (Profile S))
    (h : ∀ i ω z, ownLaw P i ω z = ownLaw Q i ω z) (i : I) : Compatible P Q {i} :=
  compatible_singleton_of_ownLaw_eq P Q i (h i)

end SameSignals

section Strict
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

/-- With one-point target alphabets the grand coalition is compatible. -/
theorem compatible_univ_of_subsingleton [∀ i, Nonempty (T i)] [∀ i, Subsingleton (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior) :
    Compatible P Q univ := by
  classical
  refine ⟨independentCoupling P Q hprior uniform, fun i _ ↦ uniform, fun i _ ↦ ?_⟩
  change Rows.distance _ _ = 0
  unfold Rows.distance
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
  have hu : (uniform : Law (T i)) z = 1 := by
    change 1 / (Fintype.card (T i) : ℝ) = 1
    rw [le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance) Fintype.card_pos]
    norm_num
  have hold : ∀ x, Rows.old ((independentCoupling P Q hprior uniform).rows (fun s ↦ s i)
      (fun t ↦ t i)) r x = (independentCoupling P Q hprior uniform).rows (fun s ↦ s i)
      (fun t ↦ t i) r z x := by
    intro x
    unfold Rows.old
    let _ : Unique (T i) := uniqueOfSubsingleton z
    rw [Fintype.sum_unique, Subsingleton.elim (default : T i) z]
  simp only [hu, one_mul, hold]
  simp [tv]

/-- If every target alphabet has one point (`K = 1`), then `L = 0`. -/
theorem limitValue_eq_zero_of_maxCard_le_one [Nonempty I] [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior)
    (hK : maxCard T ≤ 1) : limitValue P Q = 0 := by
  have : ∀ i, Subsingleton (T i) := fun i ↦ by
    have : Fintype.card (T i) ≤ 1 :=
      (Finset.le_sup (f := fun i ↦ Fintype.card (T i)) (mem_univ i)).trans hK
    exact Fintype.card_le_one_iff_subsingleton.mp this
  unfold limitValue
  rw [coverValue_eq_one_of_univ (compatible_univ_of_subsingleton P Q hprior)]
  ring

/-- **Theorem 3.2, strict inequality.** If `L > 0`, then `R_n < L` for every `n`. (This follows
from `R_n ≤ L (1 - K^{-n})`; when `K = 1` the hypothesis `L > 0` cannot hold, see
`limitValue_eq_zero_of_maxCard_le_one`.) -/
theorem marketCost_lt_limitValue [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior)
    (hL : 0 < limitValue P Q) (n : ℕ) : marketCost P Q n < limitValue P Q := by
  have hK : (0 : ℝ) < maxCard T := by
    have h1 : 0 < Fintype.card (T (Classical.arbitrary I)) := Fintype.card_pos
    have h2 := Finset.le_sup (f := fun i ↦ Fintype.card (T i)) (mem_univ (Classical.arbitrary I))
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hpos : 0 < limitValue P Q * (1 / (maxCard T : ℝ) ^ n) := by positivity
  calc marketCost P Q n ≤ limitValue P Q * (1 - 1 / (maxCard T : ℝ) ^ n) :=
        marketCost_le P Q hprior n
    _ < limitValue P Q := by nlinarith

end Strict
end PrivateForecast
end
