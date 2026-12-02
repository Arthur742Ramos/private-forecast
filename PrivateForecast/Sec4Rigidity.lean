module

public import PrivateForecast.UpperBound

/-!
# Binary forecasting structures, gluing and rigidity (Definition 4.1, Lemma 4.2)

* `margAt P J ω s`: the law of `(θ, s_J)` under `P`, evaluated at `(ω, s|_J)`.
* `compatible_of_margAt_eq` (**gluing**, Lemma 4.2(b) "⇐", in full generality): if the laws of
  `(θ, s_J)` under `μ` and of `(θ, t_J)` under `ν` coincide (same signal alphabets), then `J` is
  compatible, witnessed by identity kernels.
* `rigidity_abstract` / `rigidity` (Lemma 4.2(a)).
* `BinaryForecast P α` (Definition 4.1) and `compatible_iff_margAt_eq` (Lemma 4.2(b)).
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

/-! ### Small facts about rows -/

section RowsFacts
variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

theorem distance_eq_zero_of {O N Z : Type*} [Fintype O] [Fintype N] [Fintype Z]
    (m : O → N → Z → ℝ) (g : O → Law N)
    (h : ∀ r z x, m r z x = g r z * Rows.old m r x) : Rows.distance m g = 0 := by
  unfold Rows.distance
  refine sum_eq_zero fun r _ ↦ sum_eq_zero fun z _ ↦ ?_
  simp [tv, h]

theorem rows_apply {P : Information Ω X} {Q : Information Ω Y} (C : Coupling P Q)
    {O N : Type*} [DecidableEq O] [DecidableEq N] (o : X → O) (n : Y → N) (r : O) (z : N)
    (ω : Ω) (x : X) :
    C.rows o n r z (ω, x) =
      if o x = r then ∑ y, (if n y = z then C.weight ω x y else 0) else 0 := by
  unfold Coupling.rows
  by_cases h : o x = r
  · simp only [h, ite_true]
  · simp [h]

theorem old_rows_apply {P : Information Ω X} {Q : Information Ω Y} (C : Coupling P Q)
    {O N : Type*} [Fintype N] [DecidableEq O] (o : X → O) (n : Y → N) (r : O)
    (ω : Ω) (x : X) :
    Rows.old (C.rows o n) r (ω, x) = if o x = r then P.weight ω x else 0 := by
  rw [C.old_rows]
  by_cases h : o x = r <;> simp [h]

/-- The basic identity behind Lemma 4.2: if a player's simulation error is zero, the joint law
of the state and the new observation is obtained by applying the kernel to the joint law of the
state and the old observation. -/
theorem new_law_eq {P : Information Ω X} {Q : Information Ω Y} (C : Coupling P Q)
    {O N : Type*} [Fintype O] [Fintype N] [DecidableEq O] [DecidableEq N]
    (o : X → O) (n : Y → N) (g : O → Law N) (h : Rows.distance (C.rows o n) g = 0)
    (ω : Ω) (z : N) :
    ∑ y, (if n y = z then Q.weight ω y else 0) =
      ∑ r, g r z * ∑ x, (if o x = r then P.weight ω x else 0) := by
  have h1 : ∀ x, ∑ r, C.rows o n r z (ω, x) = ∑ y, (if n y = z then C.weight ω x y else 0) := by
    intro x
    simp only [rows_apply]
    rw [sum_ite_eq]
    simp
  have h2 : ∀ x, ∑ r, C.rows o n r z (ω, x) =
      ∑ r, g r z * (if o x = r then P.weight ω x else 0) := by
    intro x
    refine sum_congr rfl fun r _ ↦ ?_
    rw [rows_eq_of_distance_zero _ g h r z (ω, x), old_rows_apply]
  calc ∑ y, (if n y = z then Q.weight ω y else 0)
      = ∑ y, ∑ x, (if n y = z then C.weight ω x y else 0) := by
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases hy : n y = z <;> simp [hy, C.right]
    _ = ∑ x, ∑ r, g r z * (if o x = r then P.weight ω x else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← h1, h2]
    _ = _ := by
        rw [sum_comm]
        simp only [mul_sum]

theorem prior_eq_of_coupling {P : Information Ω X} {Q : Information Ω Y} (C : Coupling P Q) :
    P.prior = Q.prior := by
  funext ω
  simp only [Information.prior, mass]
  simp_rw [← C.left, ← C.right]
  exact sum_comm

/-- Zero simulation error forces every coupled pair to be a pair the kernel can produce. -/
theorem weight_eq_zero_of_kernel_zero {P : Information Ω X} {Q : Information Ω Y}
    (C : Coupling P Q) {O N : Type*} [Fintype O] [Fintype N] [DecidableEq O] [DecidableEq N]
    (o : X → O) (n : Y → N) (g : O → Law N) (h : Rows.distance (C.rows o n) g = 0)
    (ω : Ω) (x : X) (y : Y) (hg : g (o x) (n y) = 0) : C.weight ω x y = 0 := by
  have e := rows_eq_of_distance_zero _ g h (o x) (n y) (ω, x)
  rw [hg, zero_mul, rows_apply] at e
  simp only [ite_true] at e
  have hle : C.weight ω x y ≤ ∑ y', (if n y' = n y then C.weight ω x y' else 0) := by
    have := single_le_sum (f := fun y' ↦ if n y' = n y then C.weight ω x y' else 0)
      (fun y' _ ↦ by split_ifs <;> first | exact C.nonneg _ _ _ | exact le_refl 0)
      (mem_univ y)
    simpa using this
  exact le_antisymm (e ▸ hle) (C.nonneg _ _ _)

end RowsFacts

/-! ### Lemma 4.2 (a) -/

section Rigidity
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The observation `o` is correct with probability `α` in each state:
`P(θ, o = θ) = α P(θ)`. -/
def HasAccuracy (P : Information Bool X) (o : X → Bool) (α : ℝ) : Prop :=
  ∀ θ, ∑ x, (if o x = θ then P.weight θ x else 0) = α * P.prior θ

theorem sum_ite_add_sum_ite (P : Information Bool X) (o : X → Bool) (θ : Bool) :
    ∑ x, (if o x = θ then P.weight θ x else 0) + ∑ x, (if o x = !θ then P.weight θ x else 0) =
      P.prior θ := by
  rw [← sum_add_distrib]
  simp only [Information.prior, mass]
  refine sum_congr rfl fun x _ ↦ ?_
  cases h : o x <;> cases θ <;> simp

theorem law_bool_sum (p : Law Bool) : p true + p false = 1 := by
  have := p.sum_one
  simpa [mass, add_comm] using this

/-- The joint law of the state and an observation of accuracy `α`. -/
theorem sum_obs_eq {P : Information Bool X} {o : X → Bool} {α : ℝ} (hP : HasAccuracy P o α)
    (θ r : Bool) : ∑ x, (if o x = r then P.weight θ x else 0) =
      (if r = θ then α else 1 - α) * P.prior θ := by
  have := sum_ite_add_sum_ite P o θ
  rw [hP θ] at this
  by_cases hr : r = θ
  · subst hr; simp [hP r]
  · have : r = !θ := by cases r <;> cases θ <;> simp_all
    subst this
    simp only [hr, ite_false]
    linarith

/-- **Lemma 4.2 (a), abstract form.** Let the state be binary, let one player's old and new
observations `o`, `n` be binary with the same accuracy `α ≠ 1/2` under `μ` and `ν`, and let both
states have positive probability. If the player's simulation error is zero, the kernel is the
identity and the coupling only charges pairs with `o = n`. -/
theorem rigidity_abstract {P : Information Bool X} {Q : Information Bool Y} (C : Coupling P Q)
    (o : X → Bool) (n : Y → Bool) (g : Bool → Law Bool) {α : ℝ} (hα : α ≠ 1 / 2)
    (hP : HasAccuracy P o α) (hQ : HasAccuracy Q n α) (hpos : ∀ θ, 0 < P.prior θ)
    (h : Rows.distance (C.rows o n) g = 0) :
    (∀ r z, g r z = if r = z then 1 else 0) ∧
      ∀ θ x y, o x ≠ n y → C.weight θ x y = 0 := by
  have hpr := prior_eq_of_coupling C
  -- the laws of (θ, o) and (θ, n)
  have A : ∀ θ r, ∑ x, (if o x = r then P.weight θ x else 0) =
      (if r = θ then α else 1 - α) * P.prior θ := by
    intro θ r
    have := sum_ite_add_sum_ite P o θ
    rw [hP θ] at this
    by_cases hr : r = θ
    · subst hr; simp [hP r]
    · have : r = !θ := by cases r <;> cases θ <;> simp_all
      subst this
      simp only [hr, ite_false]
      linarith
  have B : ∀ θ z, ∑ y, (if n y = z then Q.weight θ y else 0) =
      (if z = θ then α else 1 - α) * P.prior θ := by
    intro θ z
    have := sum_ite_add_sum_ite Q n θ
    rw [hQ θ, ← hpr] at this
    by_cases hr : z = θ
    · subst hr; simp [hQ z, hpr]
    · have : z = !θ := by cases z <;> cases θ <;> simp_all
      subst this
      simp only [hr, ite_false]
      linarith
  have key : ∀ θ z, (if z = θ then α else 1 - α) =
      g true z * (if true = θ then α else 1 - α) + g false z * (if false = θ then α else 1 - α) := by
    intro θ z
    have e := new_law_eq C o n g h θ z
    rw [B, Fintype.sum_bool, A, A] at e
    have hp := (hpos θ).ne'
    apply mul_right_cancel₀ hp
    linarith
  have h2 : (2 * α - 1) ≠ 0 := by intro h'; apply hα; linarith
  have gz : ∀ z, g true z = (if true = z then 1 else 0) ∧ g false z = (if false = z then 1 else 0) := by
    intro z
    have e1 := key true z
    have e2 := key false z
    have hs : g true z + g false z = (if true = z then 1 else 0) + (if false = z then 1 else 0) := by
      cases z <;> simp at e1 e2 ⊢ <;> linear_combination -e1 - e2
    have hd : (g true z - g false z - ((if true = z then 1 else 0) - (if false = z then 1 else 0)))
        * (2 * α - 1) = 0 := by
      cases z <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false]
        at e1 e2 ⊢ <;> linear_combination e2 - e1
    rcases mul_eq_zero.mp hd with hd | hd
    · constructor <;> linarith
    · exact absurd hd h2
  have hg : ∀ r z, g r z = if r = z then 1 else 0 := by
    intro r z; cases r
    · exact (gz z).2
    · exact (gz z).1
  refine ⟨hg, fun θ x y hxy ↦ ?_⟩
  exact weight_eq_zero_of_kernel_zero C o n g h θ x y (by rw [hg]; simp [hxy])

end Rigidity

/-! ### Marginal laws and gluing (Lemma 4.2 (b), "⇐") -/

section Gluing
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S : I → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- The law of `(θ, s_J)` under `P`, evaluated at `(ω, s|_J)`. -/
def margAt (P : Information Ω (Profile S)) (J : Finset I) (ω : Ω) (s : Profile S) : ℝ :=
  ∑ t ∈ univ.filter (fun t : Profile S ↦ ∀ i ∈ J, t i = s i), P.weight ω t

theorem margAt_congr (P : Information Ω (Profile S)) (J : Finset I) (ω : Ω) {s t : Profile S}
    (h : ∀ i ∈ J, t i = s i) : margAt P J ω t = margAt P J ω s := by
  unfold margAt
  congr 1
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hu i hi; rw [hu i hi, h i hi]
  · intro hu i hi; rw [hu i hi, h i hi]

theorem weight_le_margAt (P : Information Ω (Profile S)) (J : Finset I) (ω : Ω) (s : Profile S) :
    P.weight ω s ≤ margAt P J ω s :=
  single_le_sum (f := P.weight ω) (fun t _ ↦ P.nonneg ω t) (by simp)

theorem margAt_nonneg (P : Information Ω (Profile S)) (J : Finset I) (ω : Ω) (s : Profile S) :
    0 ≤ margAt P J ω s :=
  (P.nonneg ω s).trans (weight_le_margAt P J ω s)

theorem margAt_eq_sum_ite (P : Information Ω (Profile S)) (J : Finset I) (ω : Ω) (s : Profile S) :
    margAt P J ω s = ∑ t, if (∀ i ∈ J, t i = s i) then P.weight ω t else 0 := by
  rw [margAt, sum_filter]

/-- The gluing coupling: draw `(θ, s_J) ∼ μ`, set `t_J = s_J`, and draw `s_{-J}` and `t_{-J}`
independently from their conditional laws. -/
def glueCoupling (P Q : Information Ω (Profile S)) (J : Finset I)
    (h : ∀ ω s, margAt P J ω s = margAt Q J ω s) : Coupling P Q where
  weight ω s t := if (∀ i ∈ J, t i = s i) then P.weight ω s * Q.weight ω t / margAt P J ω s
    else 0
  nonneg ω s t := by
    split_ifs
    · exact div_nonneg (mul_nonneg (P.nonneg _ _) (Q.nonneg _ _)) (margAt_nonneg _ _ _ _)
    · exact le_refl 0
  left ω s := by
    have e : ∑ t, (if (∀ i ∈ J, t i = s i) then P.weight ω s * Q.weight ω t / margAt P J ω s
        else 0) = P.weight ω s * margAt Q J ω s / margAt P J ω s := by
      rw [margAt_eq_sum_ite Q, mul_sum, sum_div]
      refine sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    rw [e, ← h]
    by_cases hz : margAt P J ω s = 0
    · have : P.weight ω s = 0 :=
        le_antisymm (hz ▸ weight_le_margAt P J ω s) (P.nonneg _ _)
      simp [this]
    · field_simp
  right ω t := by
    have e : ∀ s, (if (∀ i ∈ J, t i = s i) then P.weight ω s * Q.weight ω t / margAt P J ω s
        else 0) = Q.weight ω t / margAt P J ω t *
          (if (∀ i ∈ J, s i = t i) then P.weight ω s else 0) := by
      intro s
      by_cases hs : ∀ i ∈ J, t i = s i
      · have hs' : ∀ i ∈ J, s i = t i := fun i hi ↦ (hs i hi).symm
        rw [if_pos hs, if_pos hs', margAt_congr P J ω hs']
        ring
      · have hs' : ¬ ∀ i ∈ J, s i = t i := fun h' ↦ hs fun i hi ↦ (h' i hi).symm
        rw [if_neg hs, if_neg hs', mul_zero]
    simp_rw [e]
    rw [← mul_sum, ← margAt_eq_sum_ite, h]
    by_cases hz : margAt Q J ω t = 0
    · have : Q.weight ω t = 0 :=
        le_antisymm (hz ▸ weight_le_margAt Q J ω t) (Q.nonneg _ _)
      simp [this]
    · field_simp

/-- The identity kernel. -/
def idLaw {X : Type*} [Fintype X] [DecidableEq X] (r : X) : Law X where
  weight z := if r = z then 1 else 0
  nonneg z := by split_ifs <;> norm_num
  sum_one := by simp [mass]

theorem simError_glue_zero (P Q : Information Ω (Profile S)) (J : Finset I)
    (h : ∀ ω s, margAt P J ω s = margAt Q J ω s) {i : I} (hi : i ∈ J) :
    simError (glueCoupling P Q J h) i idLaw = 0 := by
  apply distance_eq_zero_of
  rintro r z ⟨ω, s⟩
  rw [rows_apply, old_rows_apply]
  have hsum : ∑ t, (if t i = z then (glueCoupling P Q J h).weight ω s t else 0) =
      if s i = z then P.weight ω s else 0 := by
    have e : ∀ t, (if t i = z then (glueCoupling P Q J h).weight ω s t else 0) =
        if s i = z then (glueCoupling P Q J h).weight ω s t else 0 := by
      intro t
      by_cases ht : ∀ j ∈ J, t j = s j
      · rw [ht i hi]
      · have : (glueCoupling P Q J h).weight ω s t = 0 := by
          simp [glueCoupling, ht]
        simp [this]
    simp_rw [e]
    by_cases hz : s i = z
    · simp only [hz, ite_true]; exact (glueCoupling P Q J h).left ω s
    · simp [hz]
  rw [hsum]
  simp only [idLaw]
  by_cases h1 : s i = r <;> by_cases h2 : r = z <;> simp_all

/-- **Gluing (Lemma 4.2 (b), "⇐"), for arbitrary finite structures with the same signal
alphabets.** If the law of `(θ, s_J)` under `μ` equals the law of `(θ, t_J)` under `ν`, then
`J` is compatible, witnessed by identity kernels. -/
theorem compatible_of_margAt_eq (P Q : Information Ω (Profile S)) (J : Finset I)
    (h : ∀ ω s, margAt P J ω s = margAt Q J ω s) : Compatible P Q J :=
  ⟨glueCoupling P Q J h, fun _ ↦ idLaw, fun _ hi ↦ simError_glue_zero P Q J h hi⟩

/-- If a coupling only charges pairs that agree on `J`, the `(θ, s_J)` and `(θ, t_J)` laws
coincide. -/
theorem margAt_eq_of_support {P Q : Information Ω (Profile S)} (C : Coupling P Q) (J : Finset I)
    (hC : ∀ ω s t, (∃ i ∈ J, s i ≠ t i) → C.weight ω s t = 0) (ω : Ω) (s₀ : Profile S) :
    margAt P J ω s₀ = margAt Q J ω s₀ := by
  rw [margAt_eq_sum_ite, margAt_eq_sum_ite]
  have e : ∀ t, (if (∀ i ∈ J, t i = s₀ i) then Q.weight ω t else 0) =
      ∑ s, (if (∀ i ∈ J, t i = s₀ i) then C.weight ω s t else 0) := by
    intro t; rw [← C.right]; split_ifs <;> simp
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← C.left]
  by_cases hs : ∀ i ∈ J, s i = s₀ i
  · rw [if_pos hs]
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases ht : ∀ i ∈ J, t i = s₀ i
    · rw [if_pos ht]
    · rw [if_neg ht]
      refine hC ω s t ?_
      by_contra hne
      push Not at hne
      exact ht fun i hi ↦ (hne i hi).symm.trans (hs i hi)
  · rw [if_neg hs]
    refine (sum_eq_zero fun t _ ↦ ?_).symm
    by_cases ht : ∀ i ∈ J, t i = s₀ i
    · rw [if_pos ht]
      refine hC ω s t ?_
      by_contra hne
      push Not at hne
      exact hs fun i hi ↦ (hne i hi).trans (ht i hi)
    · rw [if_neg ht]

/-- Compatibility of the empty group (no prior hypothesis needed when alphabets coincide and
priors agree). If every player's own experiment is the same, every singleton is compatible. -/
theorem compatible_singleton_of_margAt_eq (P Q : Information Ω (Profile S)) (i : I)
    (h : ∀ ω s, margAt P {i} ω s = margAt Q {i} ω s) : Compatible P Q {i} :=
  compatible_of_margAt_eq P Q {i} h

end Gluing

/-! ### Binary forecasting structures (Definition 4.1) and Lemma 4.2 -/

section Binary
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Player `i`'s forecast is correct with probability `α` in each state, i.e.
`HasAccuracy P (fun s ↦ s i) α`. -/
abbrev PlayerAccuracy (P : Information Bool (I → Bool)) (i : I) (α : ℝ) : Prop :=
  HasAccuracy P (fun s ↦ s i) α

/-- **Definition 4.1.** A binary forecasting structure with accuracy `α ∈ (1/2, 1)`: the state
is uniform on `Bool`, every signal is binary, and `Pr(s_i = θ | θ) = α` for all `i`, `θ`. -/
structure BinaryForecast (P : Information Bool (I → Bool)) (α : ℝ) : Prop where
  half_lt : 1 / 2 < α
  lt_one : α < 1
  prior : ∀ θ, P.prior θ = 1 / 2
  accuracy : ∀ i, PlayerAccuracy P i α

/-- **Lemma 4.2 (a).** If player `i`'s forecast has the same accuracy `α ≠ 1/2` under `μ` and `ν`
and both states have positive probability, zero simulation error forces `g_i` to be the
identity and `t_i = s_i` almost surely under the coupling. -/
theorem rigidity {P Q : Information Bool (I → Bool)} (C : Coupling P Q) (i : I)
    (g : Bool → Law Bool) {α : ℝ} (hα : α ≠ 1 / 2) (hP : PlayerAccuracy P i α)
    (hQ : PlayerAccuracy Q i α) (hpos : ∀ θ, 0 < P.prior θ) (h : simError C i g = 0) :
    (∀ r z, g r z = if r = z then 1 else 0) ∧ ∀ θ s t, s i ≠ t i → C.weight θ s t = 0 :=
  rigidity_abstract C (fun s ↦ s i) (fun t ↦ t i) g hα hP hQ hpos h

/-- Compatibility of a group whose members all have rigid experiments forces equality of the
`(θ, s_J)` and `(θ, t_J)` laws. -/
theorem margAt_eq_of_compatible {P Q : Information Bool (I → Bool)} {J : Finset I} {α : ℝ}
    (hα : α ≠ 1 / 2) (hP : ∀ i ∈ J, PlayerAccuracy P i α) (hQ : ∀ i ∈ J, PlayerAccuracy Q i α)
    (hpos : ∀ θ, 0 < P.prior θ) (hc : Compatible P Q J) (θ : Bool) (s : I → Bool) :
    margAt P J θ s = margAt Q J θ s := by
  obtain ⟨C, g, hg⟩ := hc
  refine margAt_eq_of_support C J (fun ω s t ⟨i, hi, hne⟩ ↦ ?_) θ s
  exact (rigidity C i (g i) hα (hP i hi) (hQ i hi) hpos (hg i hi)).2 ω s t hne

/-- **Lemma 4.2 (b).** For binary forecasting structures with the same accuracy, `J` is
compatible iff the law of `(θ, s_J)` under `μ` equals the law of `(θ, t_J)` under `ν`. -/
theorem compatible_iff_margAt_eq {P Q : Information Bool (I → Bool)} {α : ℝ}
    (hP : BinaryForecast P α) (hQ : BinaryForecast Q α) (J : Finset I) :
    Compatible P Q J ↔ ∀ θ s, margAt P J θ s = margAt Q J θ s := by
  constructor
  · intro hc θ s
    exact margAt_eq_of_compatible (ne_of_gt hP.half_lt) (fun i _ ↦ hP.accuracy i)
      (fun i _ ↦ hQ.accuracy i) (fun θ ↦ by rw [hP.prior]; norm_num) hc θ s
  · exact compatible_of_margAt_eq P Q J

end Binary
end PrivateForecast
