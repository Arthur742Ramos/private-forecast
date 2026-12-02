module

public import PrivateForecast.Defs

/-!
# Section 6.3: tools for games played across independent markets

Generic finite-product lemmas used for Propositions 6.4 and 6.5.

* `piLaw`: the product of a family of laws.
* `resample`: re-drawing one coordinate of a product measure (the basic identity behind
  "the data of the other markets are independent of market `k`").
* `sum_prod_marginal`: one-coordinate marginal of a product measure.
* `sum_prod_push`: products commute with push-forwards.
* `fiber_test`, `hybrid`: a Lipschitz/hybrid estimate for product measures whose factors have
  the same marginal on an observed coordinate.
* `prodLaw`, `prodRule`: the product decision rule `σ^{⊗ n}` on `n` markets;
  `payoff_prodRule`, `outcome_prodRule`.
* `deviate_le_follow`, `obedient_of_deviate_le`, `randomized_le_follow`: obedience against
  global pure and randomized deviations (randomized deviations are mixtures of pure ones).
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Sec63
open QIS

theorem law_sum (X : Type) [Fintype X] (p : Law X) : ∑ x, p x = 1 := p.sum_one

section Generic
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X]

theorem sum_prod_eq_one (r : J → X → ℝ) (hr : ∀ j, ∑ x, r j x = 1) :
    ∑ y : J → X, ∏ j, r j (y j) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hr]

/-- The product of a family of laws. -/
def piLaw (l : J → Law X) : Law (J → X) where
  weight y := ∏ j, l j (y j)
  nonneg y := prod_nonneg fun j _ ↦ (l j).nonneg _
  sum_one := sum_prod_eq_one (fun j x ↦ l j x) (fun j ↦ law_sum X (l j))

/-- Resampling one coordinate of a product weight. The `k`-th outer factor may be replaced by
any normalized weight `l`. -/
theorem resample (r : J → X → ℝ) (k : J) (l : X → ℝ) (hl : ∑ x, l x = 1)
    (F : (J → X) → ℝ) :
    ∑ z : J → X, (∏ j, r j (z j)) * F z =
      ∑ y : J → X, (∏ j, Function.update r k l j (y j)) *
        ∑ c, r k c * F (Function.update y k c) := by
  have key : ∀ (y : J → X) (c : X), (∏ j, Function.update r k l j (y j)) * r k c =
      (∏ j, r j (Function.update y k c j)) * l (y k) := by
    intro y c
    rw [← Finset.mul_prod_erase univ _ (mem_univ k),
      ← Finset.mul_prod_erase univ (fun j ↦ r j (Function.update y k c j)) (mem_univ k)]
    simp only [Function.update_self]
    have : ∏ j ∈ univ.erase k, Function.update r k l j (y j) =
        ∏ j ∈ univ.erase k, r j (Function.update y k c j) :=
      prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj)]
    rw [this]; ring
  let e : (J → X) × X ≃ (J → X) × X :=
    { toFun := fun p ↦ (Function.update p.1 k p.2, p.1 k)
      invFun := fun p ↦ (Function.update p.1 k p.2, p.1 k)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  calc ∑ z : J → X, (∏ j, r j (z j)) * F z
        = ∑ z : J → X, ∑ b, (∏ j, r j (z j)) * l b * F z := by
          refine sum_congr rfl fun z _ ↦ ?_
          rw [← sum_mul, ← mul_sum, hl, mul_one]
    _ = ∑ p : (J → X) × X, (∏ j, r j (p.1 j)) * l p.2 * F p.1 :=
          (Fintype.sum_prod_type' _).symm
    _ = ∑ p : (J → X) × X, (∏ j, r j ((e p).1 j)) * l (e p).2 * F (e p).1 :=
          (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
    _ = ∑ y : J → X, ∑ c, (∏ j, Function.update r k l j (y j)) * r k c *
          F (Function.update y k c) := by
          rw [← Fintype.sum_prod_type']
          exact sum_congr rfl fun p _ ↦ by rw [key]; rfl
    _ = _ := by simp only [mul_sum, mul_assoc]

/-- The one-coordinate marginal of a product weight. -/
theorem sum_prod_marginal (r : J → X → ℝ) (hr : ∀ j, ∑ x, r j x = 1) (k : J) (f : X → ℝ) :
    ∑ z : J → X, (∏ j, r j (z j)) * f (z k) = ∑ c, r k c * f c := by
  rw [resample r k (r k) (hr k)]
  simp only [Function.update_self, Function.update_eq_self]
  rw [← sum_mul, sum_prod_eq_one r hr, one_mul]

/-- Products commute with push-forwards. -/
theorem sum_prod_push {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Z] (f : Y → Z)
    (π : Y → ℝ) (H : (J → Z) → ℝ) :
    ∑ x : J → Z, (∏ j, ∑ y, if f y = x j then π y else 0) * H x =
      ∑ y : J → Y, (∏ j, π (y j)) * H (fun j ↦ f (y j)) := by
  have hprod : ∀ (x : J → Z) (y : J → Y), (∏ j, if f (y j) = x j then π (y j) else 0) =
      if (fun j ↦ f (y j)) = x then ∏ j, π (y j) else 0 := by
    intro x y
    by_cases h : (fun j ↦ f (y j)) = x
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨j, hj⟩ : ∃ j, f (y j) ≠ x j := by
        by_contra hc; push Not at hc; exact h (funext hc)
      exact prod_eq_zero (mem_univ j) (if_neg hj)
  calc ∑ x : J → Z, (∏ j, ∑ y, if f y = x j then π y else 0) * H x
        = ∑ x : J → Z, ∑ y : J → Y, (if (fun j ↦ f (y j)) = x then ∏ j, π (y j) else 0) * H x := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [Fintype.prod_sum, sum_mul]
          exact sum_congr rfl fun y _ ↦ by rw [hprod]
    _ = ∑ y : J → Y, ∑ x : J → Z, (if (fun j ↦ f (y j)) = x then ∏ j, π (y j) else 0) * H x :=
          sum_comm
    _ = _ := by
          refine sum_congr rfl fun y _ ↦ ?_
          simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

/-- Sum over fibers of an observation. -/
theorem sum_fibers {Z O : Type} [Fintype Z] [Fintype O] [DecidableEq O] (obs : Z → O)
    (f : Z → ℝ) : ∑ o, ∑ z, (if obs z = o then f z else 0) = ∑ z, f z := by
  rw [sum_comm]
  exact sum_congr rfl fun z _ ↦ by simp

/-- A Lipschitz test function: if `f` varies by at most `L` along each fiber of `obs`, and
`p`, `q` have the same `obs`-marginal, then `E_p f - E_q f ≤ L · TV(p, q)`. -/
theorem fiber_test {Z O : Type} [Fintype Z] [Fintype O] [DecidableEq O] (p q f : Z → ℝ) (obs : Z → O)
    (hmass : ∑ z, p z = ∑ z, q z)
    (hmarg : ∀ o, ∑ z, (if obs z = o then p z else 0) = ∑ z, (if obs z = o then q z else 0))
    {L : ℝ} (hf : ∀ z z', obs z = obs z' → f z - f z' ≤ L) :
    ∑ z, p z * f z - ∑ z, q z * f z ≤ L * tv p q := by
  classical
  have hmin : ∀ z, ∃ z0 ∈ univ.filter (fun z' ↦ obs z' = obs z),
      ∀ z' ∈ univ.filter (fun z' ↦ obs z' = obs z), f z0 ≤ f z' :=
    fun z ↦ exists_min_image _ f ⟨z, by simp⟩
  choose z0 hz0 hmin using hmin
  have hobs : ∀ z, obs (z0 z) = obs z := fun z ↦ by simpa using hz0 z
  let m : Z → ℝ := fun z ↦ f (z0 z)
  have hm : ∀ z z', obs z = obs z' → m z = m z' := by
    intro z z' h
    apply le_antisymm
    · exact hmin z (z0 z') (by simp [hobs, h])
    · exact hmin z' (z0 z) (by simp [hobs, h])
  let M : O → ℝ := fun o ↦ if h : ∃ z, obs z = o then m h.choose else 0
  have hM : ∀ z, m z = M (obs z) := by
    intro z
    have h : ∃ z', obs z' = obs z := ⟨z, rfl⟩
    simp only [M, dif_pos h]
    exact hm _ _ h.choose_spec.symm
  have hzero : ∑ z, (p z - q z) * m z = 0 := by
    simp_rw [hM]
    rw [← sum_fibers obs (fun z ↦ (p z - q z) * M (obs z))]
    refine sum_eq_zero fun o _ ↦ ?_
    have h1 : ∑ z, (if obs z = o then (p z - q z) * M (obs z) else 0) =
        ((∑ z, if obs z = o then p z else 0) - ∑ z, if obs z = o then q z else 0) * M o := by
      rw [← sum_sub_distrib, sum_mul]
      exact sum_congr rfl fun z _ ↦ by split_ifs with h <;> simp [h]
    rw [h1, hmarg o, sub_self, zero_mul]
  have hbound : ∀ z, (p z - q z) * (f z - m z) ≤ L * max (p z - q z) 0 := by
    intro z
    have h0 : 0 ≤ f z - m z := sub_nonneg.mpr (hmin z z (by simp))
    have hL : f z - m z ≤ L := hf z (z0 z) (hobs z).symm
    rcases le_total 0 (p z - q z) with h | h
    · rw [max_eq_left h, mul_comm L]; exact mul_le_mul_of_nonneg_left hL h
    · rw [max_eq_right h, mul_zero]; exact mul_nonpos_of_nonpos_of_nonneg h h0
  have hpos := positive_gap_eq_tv p q hmass
  calc ∑ z, p z * f z - ∑ z, q z * f z
        = ∑ z, (p z - q z) * (f z - m z) + ∑ z, (p z - q z) * m z := by
          rw [← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun z _ ↦ by ring
    _ ≤ ∑ z, L * max (p z - q z) 0 + 0 := by rw [hzero]; simp only [add_zero]; exact sum_le_sum fun z _ ↦ hbound z
    _ = L * tv p q := by rw [add_zero, ← mul_sum, hpos]

/-- Hybrid argument: replacing the `n` independent factors `p` by `q` one at a time changes the
expectation of `F` by at most `n · L · TV(p, q)`, if `F` varies by at most `L` when one
coordinate moves inside a fiber of `obs`. -/
theorem hybrid {Z O : Type} [Fintype Z] [Fintype O] [DecidableEq O] {n : ℕ} (p q : Z → ℝ)
    (hp0 : ∀ z, 0 ≤ p z) (hq0 : ∀ z, 0 ≤ q z) (hp1 : ∑ z, p z = 1) (hq1 : ∑ z, q z = 1)
    (obs : Z → O)
    (hmarg : ∀ o, ∑ z, (if obs z = o then p z else 0) = ∑ z, (if obs z = o then q z else 0))
    (F : (Fin n → Z) → ℝ) {L : ℝ}
    (hF : ∀ (y : Fin n → Z) (k : Fin n) (c c' : Z), obs c = obs c' →
      F (Function.update y k c) - F (Function.update y k c') ≤ L) :
    ∑ z : Fin n → Z, (∏ k, p (z k)) * F z - ∑ z : Fin n → Z, (∏ k, q (z k)) * F z ≤
      n * (L * tv p q) := by
  let r : ℕ → Fin n → Z → ℝ := fun m j ↦ if (j : ℕ) < m then q else p
  let E : ℕ → ℝ := fun m ↦ ∑ z : Fin n → Z, (∏ j, r m j (z j)) * F z
  have hE0 : E 0 = ∑ z : Fin n → Z, (∏ k, p (z k)) * F z := by simp [E, r]
  have hEn : E n = ∑ z : Fin n → Z, (∏ k, q (z k)) * F z := by simp [E, r]
  have hstep : ∀ m ∈ range n, E m - E (m + 1) ≤ L * tv p q := by
    intro m hm
    have hm' : m < n := mem_range.mp hm
    let k : Fin n := ⟨m, hm'⟩
    have hupd : Function.update (r m) k p = Function.update (r (m + 1)) k p := by
      funext j
      by_cases hj : j = k
      · subst hj; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        have : (j : ℕ) ≠ m := fun h ↦ hj (Fin.ext h)
        simp only [r]
        by_cases hlt : (j : ℕ) < m
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    have hrk : r m k = p := by simp [r, k]
    have hrk1 : r (m + 1) k = q := by simp [r, k]
    let W : (Fin n → Z) → ℝ := fun y ↦ ∏ j, Function.update (r m) k p j (y j)
    have hW0 : ∀ y, 0 ≤ W y := fun y ↦ prod_nonneg fun j _ ↦ by
      by_cases hj : j = k
      · subst hj; simp [hp0]
      · rw [Function.update_of_ne hj]; simp only [r]; split_ifs <;> simp [hp0, hq0]
    have hW1 : ∑ y, W y = 1 := sum_prod_eq_one _ fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp [hp1]
      · rw [Function.update_of_ne hj]; simp only [r]; split_ifs <;> simp [hp1, hq1]
    have h1 : E m = ∑ y, W y * ∑ c, p c * F (Function.update y k c) := by
      simp only [E]; rw [resample (r m) k p hp1, hrk]
    have h2 : E (m + 1) = ∑ y, W y * ∑ c, q c * F (Function.update y k c) := by
      simp only [E]; rw [resample (r (m + 1)) k p hp1, hrk1, ← hupd]
    rw [h1, h2, ← sum_sub_distrib]
    calc ∑ y, (W y * ∑ c, p c * F (Function.update y k c) -
            W y * ∑ c, q c * F (Function.update y k c))
          ≤ ∑ y, W y * (L * tv p q) := by
            refine sum_le_sum fun y _ ↦ ?_
            rw [← mul_sub]
            refine mul_le_mul_of_nonneg_left ?_ (hW0 y)
            exact fiber_test p q (fun c ↦ F (Function.update y k c)) obs (by rw [hp1, hq1]) hmarg
              (fun c c' h ↦ hF y k c c' h)
      _ = L * tv p q := by rw [← sum_mul, hW1, one_mul]
  calc ∑ z : Fin n → Z, (∏ k, p (z k)) * F z - ∑ z : Fin n → Z, (∏ k, q (z k)) * F z
        = ∑ m ∈ range n, (E m - E (m + 1)) := by rw [sum_range_sub', hE0, hEn]
    _ ≤ ∑ m ∈ range n, L * tv p q := sum_le_sum hstep
    _ = n * (L * tv p q) := by simp

end Generic


section Payoff
variable {Ω Sg Ac : Type} [Fintype Ω] [Fintype Sg] [Fintype Ac]

/-- The joint weight of state, signal profile and action profile in one market. -/
def oneWeight (P : Information Ω Sg) (σ : Ω → Sg → Law Ac) (x : Ω × Sg × Ac) : ℝ :=
  P.weight x.1 x.2.1 * σ x.1 x.2.1 x.2.2

theorem oneWeight_nonneg (P : Information Ω Sg) (σ : Ω → Sg → Law Ac) (x : Ω × Sg × Ac) :
    0 ≤ oneWeight P σ x := mul_nonneg (P.nonneg _ _) ((σ _ _).nonneg _)

theorem payoff_eq_sum (P : Information Ω Sg) (σ : Ω → Sg → Law Ac) (v : Ω → Sg → Ac → ℝ) :
    payoff P σ v = ∑ x : Ω × Sg × Ac, oneWeight P σ x * v x.1 x.2.1 x.2.2 := by
  unfold payoff Rows.expected oneWeight
  rw [Fintype.sum_prod_type]; refine sum_congr rfl fun ω _ ↦ ?_
  rw [Fintype.sum_prod_type]; refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_sum]; exact sum_congr rfl fun a _ ↦ by ring

theorem sum_oneWeight (P : Information Ω Sg) (σ : Ω → Sg → Law Ac) :
    ∑ x, oneWeight P σ x = 1 := by
  have h := payoff_eq_sum P σ (fun _ _ _ ↦ 1)
  simp only [mul_one] at h
  rw [← h]
  unfold payoff Rows.expected
  simp only [mul_one]
  rw [← P.total]
  exact sum_congr rfl fun ω _ ↦ sum_congr rfl fun s _ ↦ by rw [law_sum Ac (σ ω s), mul_one]

theorem payoff_nonneg (P : Information Ω Sg) (σ : Ω → Sg → Law Ac) (v : Ω → Sg → Ac → ℝ)
    (hv : ∀ ω s a, 0 ≤ v ω s a) : 0 ≤ payoff P σ v :=
  sum_nonneg fun ω _ ↦ sum_nonneg fun s _ ↦ mul_nonneg (P.nonneg _ _)
    (sum_nonneg fun a _ ↦ mul_nonneg ((σ ω s).nonneg a) (hv ω s a))

/-- Linearity of the payoff in the integrand. -/
theorem payoff_sum {Φ : Type} [Fintype Φ] (P : Information Ω Sg) (σ : Ω → Sg → Law Ac)
    (c : Φ → ℝ) (U : Φ → Ω → Sg → Ac → ℝ) :
    payoff P σ (fun ω s a ↦ ∑ φ, c φ * U φ ω s a) = ∑ φ, c φ * payoff P σ (U φ) := by
  simp only [payoff, Rows.expected, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun ω _ ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun φ _ ↦ by ring

theorem payoff_sub (P : Information Ω Sg) (σ : Ω → Sg → Law Ac) (v w : Ω → Sg → Ac → ℝ) :
    payoff P σ v - payoff P σ w = payoff P σ (fun ω s a ↦ v ω s a - w ω s a) := by
  simp only [payoff, Rows.expected, mul_sub, sum_sub_distrib]

/-- A signal-free integrand only sees the state/action outcome. -/
theorem payoff_outcome (P : Information Ω Sg) (σ : Ω → Sg → Law Ac) (v : Ω → Ac → ℝ) :
    payoff P σ (fun ω _ a ↦ v ω a) = ∑ ω, ∑ a, Regret.outcome P σ ω a * v ω a := by
  unfold payoff Rows.expected Regret.outcome
  refine sum_congr rfl fun ω _ ↦ ?_
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem payoff_eq_of_outcome {Tg : Type} [Fintype Tg] (P : Information Ω Sg)
    (Q : Information Ω Tg) (σ : Ω → Sg → Law Ac) (τ : Ω → Tg → Law Ac)
    (h : Regret.outcome Q τ = Regret.outcome P σ) (v : Ω → Ac → ℝ) :
    payoff Q τ (fun ω _ a ↦ v ω a) = payoff P σ (fun ω _ a ↦ v ω a) := by
  rw [payoff_outcome, payoff_outcome, h]

end Payoff

section Obedience
variable {I Ω Sg : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Sg]
  {Act : I → Type} [∀ i, Fintype (Act i)] {Old : I → Type} [∀ i, Fintype (Old i)]
  (G : Game I Ω Act) (o : (i : I) → Sg → Old i) (P : Information Ω Sg)
  (σ : Ω → Sg → Law ((i : I) → Act i))

private theorem cell_sum (i : I) (F : Old i → Ω × Sg → ℝ) :
    (∑ r, ∑ x : Ω × Sg, (by classical exact if o i x.2 = r then P.weight x.1 x.2 else 0) * F r x) =
      ∑ ω, ∑ s, P.weight ω s * F (o i s) (ω, s) := by
  classical
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun s _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq]
  simp

/-- Obedience in every own-signal cell gives obedience against every global pure deviation. -/
theorem deviate_le_follow (hσ : G.Obedient o P σ) (i : I) (d : Old i → Act i → Act i) :
    G.deviate o P σ i d ≤ G.follow P σ i := by
  classical
  have h1 := cell_sum o P i (fun r x ↦ Rows.expected (σ x.1 x.2)
    (fun a ↦ G.utility i x.1 (Function.update a i (d r (a i)))))
  have h2 := cell_sum o P i (fun _ x ↦ Rows.expected (σ x.1 x.2) (G.utility i x.1))
  have hle := sum_le_sum fun r (_ : r ∈ (univ : Finset (Old i))) ↦ hσ i r (d r)
  unfold Game.deviate Game.follow payoff
  rw [← h1]
  convert hle using 1
  rw [← h2]

/-- Conversely, obedience against global pure deviations is obedience. -/
theorem obedient_of_deviate_le (h : ∀ i d, G.deviate o P σ i d ≤ G.follow P σ i) :
    G.Obedient o P σ := by
  classical
  intro i r e
  let d : Old i → Act i → Act i := fun r' α ↦ if r' = r then e α else α
  have hd := h i d
  have key : ∀ x : Ω × Sg, (if o i x.2 = r then P.weight x.1 x.2 else 0) *
      (Rows.expected (σ x.1 x.2) (fun a ↦ G.utility i x.1 (Function.update a i (e (a i)))) -
        Rows.expected (σ x.1 x.2) (G.utility i x.1)) =
      P.weight x.1 x.2 *
      (Rows.expected (σ x.1 x.2) (fun a ↦ G.utility i x.1 (Function.update a i (d (o i x.2) (a i)))) -
        Rows.expected (σ x.1 x.2) (G.utility i x.1)) := by
    intro x
    by_cases hx : o i x.2 = r
    · simp [hx, d]
    · simp [hx, d, Function.update_eq_self]
  have hsum : (∑ x : Ω × Sg, (if o i x.2 = r then P.weight x.1 x.2 else 0) *
        Rows.expected (σ x.1 x.2) (fun a ↦ G.utility i x.1 (Function.update a i (e (a i))))) -
      ∑ x : Ω × Sg, (if o i x.2 = r then P.weight x.1 x.2 else 0) *
        Rows.expected (σ x.1 x.2) (G.utility i x.1) =
      G.deviate o P σ i d - G.follow P σ i := by
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub, key]
    unfold Game.deviate Game.follow payoff
    rw [← sum_sub_distrib, Fintype.sum_prod_type]
    exact sum_congr rfl fun ω _ ↦ by rw [← sum_sub_distrib]; simp only [mul_sub]
  have : G.deviate o P σ i d - G.follow P σ i ≤ 0 := by linarith
  convert sub_nonpos.mp (hsum ▸ this) using 1

/-- Obedience against randomized deviations: the deviating player draws `b` from a law that
depends on its own signal and recommendation and then plays `h b (own recommendation)`.
A randomized deviation is a mixture of pure ones. -/
theorem randomized_le_follow (hσ : G.Obedient o P σ) (i : I) {B : Type} [Fintype B]
    (l : Old i → Act i → Law B) (h : B → Act i → Act i) :
    payoff P σ (fun ω s a ↦ ∑ b, l (o i s) (a i) b *
      G.utility i ω (Function.update a i (h b (a i)))) ≤ G.follow P σ i := by
  classical
  let r : Old i × Act i → B → ℝ := fun j b ↦ l j.1 j.2 b
  have hr : ∀ j, ∑ b, r j b = 1 := fun j ↦ law_sum B (l j.1 j.2)
  have hmix : (fun ω s (a : (j : I) → Act j) ↦ ∑ b, l (o i s) (a i) b *
      G.utility i ω (Function.update a i (h b (a i)))) =
      fun ω s a ↦ ∑ φ : Old i × Act i → B, (∏ j, r j (φ j)) *
        G.utility i ω (Function.update a i (h (φ (o i s, a i)) (a i))) := by
    funext ω s a
    exact (sum_prod_marginal r hr (o i s, a i)
      (fun b ↦ G.utility i ω (Function.update a i (h b (a i))))).symm
  rw [hmix, payoff_sum]
  calc ∑ φ : Old i × Act i → B, (∏ j, r j (φ j)) * payoff P σ (fun ω s a ↦
          G.utility i ω (Function.update a i (h (φ (o i s, a i)) (a i))))
        ≤ ∑ φ : Old i × Act i → B, (∏ j, r j (φ j)) * G.follow P σ i := by
          refine sum_le_sum fun φ _ ↦ mul_le_mul_of_nonneg_left ?_
            (prod_nonneg fun j _ ↦ (l j.1 j.2).nonneg _)
          exact deviate_le_follow G o P σ hσ i (fun r α ↦ h (φ (r, α)) α)
    _ = G.follow P σ i := by rw [← sum_mul, sum_prod_eq_one r hr, one_mul]

end Obedience

section Market
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Independent draws of one action profile per market. -/
def prodLaw {A : I → Type} [∀ i, Fintype (A i)] {n : ℕ} (p : Fin n → Law (Profile A)) :
    Law (Profile (fun i ↦ Fin n → A i)) where
  weight a := ∏ k, p k (market a k)
  nonneg a := prod_nonneg fun k _ ↦ (p k).nonneg _
  sum_one := by
    show ∑ a, ∏ k, p k (market a k) = 1
    rw [Fintype.sum_equiv (marketEquiv A n) (fun a ↦ ∏ k, p k (market a k)) (fun b : Fin n → Profile A ↦ ∏ k, p k (b k))
      (fun _ ↦ rfl)]
    exact sum_prod_eq_one (fun k b ↦ p k b) (fun k ↦ law_sum _ (p k))

variable {Ω : Type} [Fintype Ω] {S A : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

/-- The product rule `σ^{⊗ n}`: in every market, the one-market rule applied to that market's
state and signal profile, independently across markets. -/
def prodRule (σ : Ω → Profile S → Law (Profile A)) (n : ℕ) :
    (Fin n → Ω) → Profile (fun i ↦ Fin n → S i) → Law (Profile (fun i ↦ Fin n → A i)) :=
  fun θ s ↦ prodLaw (fun k ↦ σ (θ k) (market s k))

/-- Rearranging a block of `n` markets market by market. -/
def blockEquiv (Ω : Type) (S A : I → Type) (n : ℕ) :
    (Fin n → Ω × Profile S × Profile A) ≃
      (Fin n → Ω) × Profile (fun i ↦ Fin n → S i) × Profile (fun i ↦ Fin n → A i) where
  toFun x := (fun k ↦ (x k).1, fun i k ↦ (x k).2.1 i, fun i k ↦ (x k).2.2 i)
  invFun p := fun k ↦ (p.1 k, fun i ↦ p.2.1 i k, fun i ↦ p.2.2 i k)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Under `μ^{⊗ n}` and `σ^{⊗ n}`, market data are i.i.d. with the one-market law. -/
theorem payoff_prodRule (P : Information Ω (Profile S)) (σ : Ω → Profile S → Law (Profile A))
    (n : ℕ) (v : (Fin n → Ω) → Profile (fun i ↦ Fin n → S i) →
      Profile (fun i ↦ Fin n → A i) → ℝ) :
    payoff (power P n) (prodRule σ n) v =
      ∑ x : Fin n → Ω × Profile S × Profile A, (∏ k, oneWeight P σ (x k)) *
        v (fun k ↦ (x k).1) (fun i k ↦ (x k).2.1 i) (fun i k ↦ (x k).2.2 i) := by
  rw [payoff_eq_sum]
  refine (Fintype.sum_equiv (blockEquiv Ω S A n) _ _ (fun x ↦ ?_)).symm
  simp only [oneWeight, prod_mul_distrib]
  rfl

theorem payoff_prodRule_market (P : Information Ω (Profile S))
    (σ : Ω → Profile S → Law (Profile A)) (n : ℕ) (k : Fin n)
    (h : Ω × Profile S × Profile A → ℝ) :
    payoff (power P n) (prodRule σ n) (fun θ s a ↦ h (θ k, market s k, market a k)) =
      payoff P σ (fun ω s a ↦ h (ω, s, a)) := by
  rw [payoff_prodRule, payoff_eq_sum]
  exact sum_prod_marginal (fun _ ↦ oneWeight P σ) (fun _ ↦ sum_oneWeight P σ) k h

theorem outcome_prodRule (P : Information Ω (Profile S)) (σ : Ω → Profile S → Law (Profile A))
    (n : ℕ) (θ : Fin n → Ω) (a : Profile (fun i ↦ Fin n → A i)) :
    Regret.outcome (power P n) (prodRule σ n) θ a =
      ∏ k, Regret.outcome P σ (θ k) (market a k) := by
  unfold Regret.outcome
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (marketEquiv S n) _ _ (fun s ↦ ?_)
  simp only [power, prodRule, prodLaw, ← prod_mul_distrib]
  rfl

theorem outcome_prodRule_eq {T : I → Type} [∀ i, Fintype (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (σ : Ω → Profile S → Law (Profile A)) (τ : Ω → Profile T → Law (Profile A))
    (h : Regret.outcome Q τ = Regret.outcome P σ) (n : ℕ) :
    Regret.outcome (power Q n) (prodRule τ n) = Regret.outcome (power P n) (prodRule σ n) := by
  funext θ a
  rw [outcome_prodRule, outcome_prodRule, h]

/-- The `k`-th market action profile after a player replaces its own block of actions. -/
theorem market_update {n : ℕ} (a : Profile (fun i ↦ Fin n → A i)) (i : I) (b : Fin n → A i)
    (k : Fin n) : market (Function.update a i b) k = Function.update (market a k) i (b k) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [market]
  · simp [market, Function.update_of_ne hj]

end Market

end Sec63
end PrivateForecast
