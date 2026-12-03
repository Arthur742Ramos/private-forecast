module

public import PrivateForecast.Sec63Additive

/-!
# Section 6.3: Proposition 6.5 (Lipschitz block games)

Let `G` be an `n`-market game in which each player chooses an action in every market, and let
`σ₁^{⊗ n}` be obedient for `(G, μ^{⊗ n})`. If changing the state and the other players'
actions in one market (player `i`'s actions held fixed) changes `u_i` by at most `C/n`, then
`ω_σ` has an exact reproduction under `ν^{⊗ n}` whose regret against every block deviation is
at most `2 C R(μ, ν)`.

Proof structure (following the paper, with the replacement-variable coupling replaced by a
hybrid argument, `Sec63.hybrid`): for a coupling `γ` and kernels `g` with simulation errors
`≤ e`, the product of the transported rule `τ₁ = γ.rule σ₁` reproduces `ω_σ`.
For player `i`, one market carries `z = ((θ, s, a), t_i)`, observed coordinate
`(s_i, a_i, t_i)`:
* `actual`: the law of `z` under `γ` and `σ₁`;
* `sim`: the simulated law, `t_i ∼ g_i(· | s_i)` independent of the rest;
* `repl`: the replacement law, same `(s_i, a_i, t_i)`-marginal as `actual`, and conditional law
  of the rest given `(s_i, a_i, t_i)` equal to the source conditional given `(s_i, a_i)`.
`TV(actual, sim) = e_i` (`tv_actual_sim`), `TV(repl, sim) ≤ TV(actual, sim)`
(`tv_repl_sim_le`), so `TV(actual, repl) ≤ 2 e_i`. The hybrid argument bounds the change of the
block deviation payoff by `n · (C/n) · 2 e_i`; in the replacement world the block deviation is
a randomized source deviation (`randomized_le_follow`), so it gains nothing; and the follow
payoff is exactly the source one.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Sec63
open QIS

section Laws
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
  {S T Act : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, Fintype (Act i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (Act i)]
  {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
  (C : Coupling P Q) (σ1 : Ω → Profile S → Law (Profile Act)) (i : I)

/-- One market from player `i`'s point of view: `((θ, s, a), t_i)`. -/
abbrev Cell (Ω : Type) (S T Act : I → Type) (i : I) :=
  (Ω × Profile S × Profile Act) × T i

/-- Player `i`'s source observation and recommendation. -/
def own (w : Ω × Profile S × Profile Act) : S i × Act i := (w.2.1 i, w.2.2 i)

/-- The observed coordinate `(s_i, a_i, t_i)`. -/
def obs (z : Cell Ω S T Act i) : (S i × Act i) × T i := (own i z.1, z.2)

/-- The actual one-market law of `((θ, s, a), t_i)` under the coupling and `σ₁`. -/
def actual (z : Cell Ω S T Act i) : ℝ :=
  (∑ t, if t i = z.2 then C.weight z.1.1 z.1.2.1 t else 0) * σ1 z.1.1 z.1.2.1 z.1.2.2

/-- The simulated law: `t_i ∼ g_i(· | s_i)` independently. -/
def sim (P' : Information Ω (Profile S)) (g : S i → Law (T i)) (z : Cell Ω S T Act i) : ℝ :=
  oneWeight P' σ1 z.1 * g (z.1.2.1 i) z.2

/-- The source mass of an own cell `(s_i, a_i)`. -/
def srcMass (P' : Information Ω (Profile S)) (o : S i × Act i) : ℝ :=
  ∑ w, if own i w = o then oneWeight P' σ1 w else 0

/-- The actual weight of `(s_i, a_i, t_i)`. -/
def ownWeight (o : S i × Act i) (ti : T i) : ℝ :=
  ∑ z, if obs i z = (o, ti) then actual C σ1 i z else 0

theorem actual_nonneg (z : Cell Ω S T Act i) : 0 ≤ actual C σ1 i z :=
  mul_nonneg (sum_nonneg fun t _ ↦ by split_ifs <;> simp [C.nonneg]) ((σ1 _ _).nonneg _)

theorem ownWeight_nonneg (o : S i × Act i) (ti : T i) : 0 ≤ ownWeight C σ1 i o ti :=
  sum_nonneg fun z _ ↦ by split_ifs <;> simp [actual_nonneg]

/-- The conditional law of `t_i` given `(s_i, a_i)` under the actual law. -/
def kappa (fb : S i → Law (T i)) (o : S i × Act i) : Law (T i) :=
  conditional (ownWeight C σ1 i o) (ownWeight_nonneg C σ1 i o) (fb o.1)

/-- The replacement law. -/
def repl (fb : S i → Law (T i)) (z : Cell Ω S T Act i) : ℝ :=
  oneWeight P σ1 z.1 * kappa C σ1 i fb (own i z.1) z.2

theorem sum_actual_cell (w : Ω × Profile S × Profile Act) :
    ∑ ti, actual C σ1 i (w, ti) = oneWeight P σ1 w := by
  simp only [actual, oneWeight]
  rw [← sum_mul, sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [C.left]

theorem sum_actual : ∑ z, actual C σ1 i z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sum_actual_cell]
  exact sum_oneWeight P σ1

theorem sum_obs_fiber (f : Ω × Profile S × Profile Act → ℝ) (o : S i × Act i) (ti : T i) :
    ∑ z : Cell Ω S T Act i, (if obs i z = (o, ti) then f z.1 else 0) =
      ∑ w, if own i w = o then f w else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [obs, Prod.mk.injEq, ite_and]
  by_cases h : own i w = o <;> simp [h]

theorem mass_ownWeight (o : S i × Act i) :
    ∑ ti, ownWeight C σ1 i o ti = srcMass σ1 i P o := by
  simp only [ownWeight, srcMass]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [obs, Prod.mk.injEq, ite_and]
  by_cases h : own i w = o
  · simp only [h, ite_true, sum_ite_eq, mem_univ]
    exact sum_actual_cell C σ1 i w
  · simp [h]

theorem srcMass_mul_kappa (fb : S i → Law (T i)) (o : S i × Act i) (ti : T i) :
    srcMass σ1 i P o * kappa C σ1 i fb o ti = ownWeight C σ1 i o ti := by
  rw [← mass_ownWeight C σ1 i o]
  exact mass_mul_conditional _ _ _ _

theorem srcMass_nonneg (o : S i × Act i) : 0 ≤ srcMass σ1 i P o :=
  sum_nonneg fun w _ ↦ by split_ifs <;> simp [oneWeight_nonneg]

/-- The replacement law has the actual `(s_i, a_i, t_i)`-marginal. -/
theorem marg_repl (fb : S i → Law (T i)) (ob : (S i × Act i) × T i) :
    ∑ z, (if obs i z = ob then actual C σ1 i z else 0) =
      ∑ z, (if obs i z = ob then repl C σ1 i fb z else 0) := by
  obtain ⟨o, ti⟩ := ob
  have h1 : ∑ z, (if obs i z = (o, ti) then repl C σ1 i fb z else 0) =
      ∑ z : Cell Ω S T Act i, (if obs i z = (o, ti) then
        (fun w ↦ oneWeight P σ1 w * kappa C σ1 i fb o ti) z.1 else 0) := by
    refine sum_congr rfl fun z _ ↦ ?_
    split_ifs with h
    · simp only [repl]
      have h' := Prod.mk.inj h
      rw [show own i z.1 = o from h'.1, show z.2 = ti from h'.2]
    · rfl
  rw [h1]
  symm
  refine (sum_obs_fiber i (fun w ↦ oneWeight P σ1 w * kappa C σ1 i fb o ti) o ti).trans ?_
  change _ = ownWeight C σ1 i o ti
  rw [← srcMass_mul_kappa C σ1 i fb, srcMass, sum_mul]
  exact sum_congr rfl fun w _ ↦ by split_ifs <;> simp

theorem repl_nonneg (fb : S i → Law (T i)) (z) : 0 ≤ repl C σ1 i fb z :=
  mul_nonneg (oneWeight_nonneg _ _ _) ((kappa C σ1 i fb _).nonneg _)

theorem sum_repl (fb : S i → Law (T i)) : ∑ z, repl C σ1 i fb z = 1 := by
  rw [← sum_fibers (fun z : Cell Ω S T Act i ↦ obs i z), ← sum_actual C σ1 i,
    ← sum_fibers (fun z : Cell Ω S T Act i ↦ obs i z)]
  exact sum_congr rfl fun ob _ ↦ (marg_repl C σ1 i fb ob).symm

/-- The simulation error is the TV distance between the actual and simulated laws. -/
theorem tv_actual_sim (g : S i → Law (T i)) :
    tv (actual C σ1 i) (sim σ1 i P g) = simError C i g := by
  let R : Ω → Profile S → T i → ℝ := fun ω s ti ↦ ∑ t, if t i = ti then C.weight ω s t else 0
  let D : Ω → Profile S → T i → ℝ := fun ω s ti ↦ |R ω s ti - g (s i) ti * P.weight ω s|
  have hA : tv (actual C σ1 i) (sim σ1 i P g) = (∑ ω, ∑ s, ∑ ti, D ω s ti) / 2 := by
    unfold tv
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ ↦ ?_
    have : ∀ a ti, |actual C σ1 i ((ω, s, a), ti) - sim σ1 i P g ((ω, s, a), ti)| =
        σ1 ω s a * D ω s ti := by
      intro a ti
      simp only [actual, sim, oneWeight, D, R]
      rw [show ∀ x y z w : ℝ, x * y - z * y * w = y * (x - w * z) from fun _ _ _ _ ↦ by ring,
        abs_mul, abs_of_nonneg ((σ1 ω s).nonneg a)]
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun ti _ ↦ ?_
    rw [← sum_mul, law_sum _ (σ1 ω s), one_mul]
  have hpt : ∀ r zz (x : Ω × Profile S),
      |C.rows (fun s ↦ s i) (fun t ↦ t i) r zz x -
        g r zz * Rows.old (C.rows (fun s ↦ s i) (fun t ↦ t i)) r x| =
      if x.2 i = r then D x.1 x.2 zz else 0 := by
    intro r zz x
    rw [C.old_rows]
    unfold Coupling.rows
    by_cases h : x.2 i = r
    · simp only [h, ite_true, D, R]
      rw [← h]
      congr 3
      funext t
      congr
    · simp [h]
  rw [hA, simError]
  unfold Rows.distance tv
  simp only [hpt]
  simp only [← sum_div]
  congr 1
  have hr : ∀ zz, ∑ r : S i, ∑ x : Ω × Profile S, (if x.2 i = r then D x.1 x.2 zz else 0) =
      ∑ x : Ω × Profile S, D x.1 x.2 zz := fun zz ↦ by rw [sum_comm]; simp
  symm
  rw [sum_comm]
  simp_rw [hr]
  rw [sum_comm, Fintype.sum_prod_type]

theorem sum_obs_fiber' (f : Cell Ω S T Act i → ℝ) (F : Ω × Profile S × Profile Act → ℝ)
    (o : S i × Act i) (ti : T i) (hf : ∀ z, obs i z = (o, ti) → f z = F z.1) :
    ∑ z : Cell Ω S T Act i, (if obs i z = (o, ti) then f z else 0) =
      ∑ w, if own i w = o then F w else 0 := by
  rw [← sum_obs_fiber i F o ti]
  exact sum_congr rfl fun z _ ↦ by split_ifs with h; exacts [hf z h, rfl]

/-- Conditioning on `(s_i, a_i)` only moves the `(s_i, a_i, t_i)`-marginal, so the replacement
law is no farther from the simulated law than the actual law is. -/
theorem tv_repl_sim_le (fb g : S i → Law (T i)) :
    tv (repl C σ1 i fb) (sim σ1 i P g) ≤ tv (actual C σ1 i) (sim σ1 i P g) := by
  unfold tv
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  let φ : (S i × Act i) × T i → ℝ := fun ob ↦ |kappa C σ1 i fb ob.1 ob.2 - g ob.1.1 ob.2|
  have h1 : ∀ z, |repl C σ1 i fb z - sim σ1 i P g z| = oneWeight P σ1 z.1 * φ (obs i z) := by
    intro z
    rw [repl, sim, ← mul_sub, abs_mul, abs_of_nonneg (oneWeight_nonneg _ _ _)]
    rfl
  have hsim : ∀ ob : (S i × Act i) × T i, ∑ z, (if obs i z = ob then sim σ1 i P g z else 0) =
      srcMass σ1 i P ob.1 * g ob.1.1 ob.2 := by
    rintro ⟨o, ti⟩
    rw [sum_obs_fiber' i _ (fun w ↦ oneWeight P σ1 w * g o.1 ti) o ti, srcMass, sum_mul]
    · exact sum_congr rfl fun w _ ↦ by split_ifs <;> simp
    · intro z hz
      have h' := Prod.mk.inj hz
      simp only [sim]
      rw [show z.1.2.1 i = o.1 from congrArg Prod.fst h'.1, h'.2]
  calc ∑ z, |repl C σ1 i fb z - sim σ1 i P g z|
        = ∑ ob, ∑ z, (if obs i z = ob then oneWeight P σ1 z.1 * φ ob else 0) := by
          rw [← sum_fibers (fun z : Cell Ω S T Act i ↦ obs i z)]
          refine sum_congr rfl fun ob _ ↦ sum_congr rfl fun z _ ↦ ?_
          split_ifs with h
          · rw [h1, h]
          · rfl
    _ = ∑ ob : (S i × Act i) × T i, srcMass σ1 i P ob.1 * φ ob := by
          refine sum_congr rfl fun ob _ ↦ ?_
          obtain ⟨o, ti⟩ := ob
          rw [sum_obs_fiber' i _ (fun w ↦ oneWeight P σ1 w * φ (o, ti)) o ti, srcMass, sum_mul]
          · exact sum_congr rfl fun w _ ↦ by split_ifs <;> simp
          · intro z _; rfl
    _ = ∑ ob : (S i × Act i) × T i, |ownWeight C σ1 i ob.1 ob.2 -
          ∑ z, (if obs i z = ob then sim σ1 i P g z else 0)| := by
          refine sum_congr rfl fun ob _ ↦ ?_
          rw [hsim, ← srcMass_mul_kappa C σ1 i fb, ← mul_sub, abs_mul,
            abs_of_nonneg (srcMass_nonneg σ1 i _)]
    _ ≤ ∑ ob : (S i × Act i) × T i, ∑ z,
          (if obs i z = ob then |actual C σ1 i z - sim σ1 i P g z| else 0) := by
          refine sum_le_sum fun ob _ ↦ ?_
          rw [ownWeight, ← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact sum_congr rfl fun z _ ↦ by split_ifs <;> simp
    _ = ∑ z, |actual C σ1 i z - sim σ1 i P g z| :=
          sum_fibers (fun z : Cell Ω S T Act i ↦ obs i z) _

/-- `TV(actual, repl) ≤ 2 e_i`. -/
theorem tv_actual_repl (g : S i → Law (T i)) :
    tv (actual C σ1 i) (repl C σ1 i g) ≤ 2 * simError C i g := by
  calc tv (actual C σ1 i) (repl C σ1 i g)
        ≤ tv (actual C σ1 i) (sim σ1 i P g) + tv (sim σ1 i P g) (repl C σ1 i g) :=
          tv_triangle _ _ _
    _ ≤ simError C i g + simError C i g := by
          rw [tv_symm (sim σ1 i P g), tv_actual_sim]
          exact add_le_add le_rfl ((tv_repl_sim_le C σ1 i g g).trans (tv_actual_sim C σ1 i g).le)
    _ = 2 * simError C i g := by ring

/-- The actual block law: deviation payoffs under `ν^{⊗ n}` and `τ₁^{⊗ n}` that depend on
target signals only through player `i`'s are expectations under `actual^{⊗ n}`. -/
theorem actual_block (fa : Law (Profile Act)) (n : ℕ)
    (V : (Fin n → Ω) → (Fin n → T i) → Profile (fun j ↦ Fin n → Act j) → ℝ) :
    payoff (power Q n) (prodRule (C.rule σ1 fa) n) (fun θ tt aa ↦ V θ (tt i) aa) =
      ∑ z : Fin n → Cell Ω S T Act i, (∏ k, actual C σ1 i (z k)) *
        V (fun k ↦ (z k).1.1) (fun k ↦ (z k).2) (fun j k ↦ (z k).1.2.2 j) := by
  rw [payoff_prodRule]
  let π : (Ω × Profile S × Profile Act) × Profile T → ℝ :=
    fun y ↦ C.weight y.1.1 y.1.2.1 y.2 * σ1 y.1.1 y.1.2.1 y.1.2.2
  let f : (Ω × Profile S × Profile Act) × Profile T → Ω × Profile T × Profile Act :=
    fun y ↦ (y.1.1, y.2, y.1.2.2)
  let h : (Ω × Profile S × Profile Act) × Profile T → Cell Ω S T Act i := fun y ↦ (y.1, y.2 i)
  have hW : ∀ x, oneWeight Q (C.rule σ1 fa) x = ∑ y, if f y = x then π y else 0 := by
    rintro ⟨ω, t, a⟩
    simp only [oneWeight, C.weight_mul_rule, Coupling.transport]
    simp [f, π, Fintype.sum_prod_type, ite_and, Finset.sum_ite_irrel]
  have hA : ∀ z, actual C σ1 i z = ∑ y, if h y = z then π y else 0 := by
    rintro ⟨w, ti⟩
    simp only [actual, sum_mul]
    simp [h, π, Fintype.sum_prod_type, ite_and, Finset.sum_ite_irrel]
  simp only [hW, hA]
  have e1 := sum_prod_push f π (fun x : Fin n → Ω × Profile T × Profile Act ↦
    V (fun k ↦ (x k).1) (fun k ↦ (x k).2.1 i) (fun j k ↦ (x k).2.2 j))
  have e2 := sum_prod_push h π (fun z : Fin n → Cell Ω S T Act i ↦
    V (fun k ↦ (z k).1.1) (fun k ↦ (z k).2) (fun j k ↦ (z k).1.2.2 j))
  beta_reduce at e1 e2
  rw [e1, e2]

/-- The deviation payoff of player `i` in a block, in cell coordinates. -/
def blockF {n : ℕ} (G : Game I (Fin n → Ω) (fun j ↦ Fin n → Act j))
    (d : (Fin n → T i) → (Fin n → Act i) → (Fin n → Act i))
    (z : Fin n → Cell Ω S T Act i) : ℝ :=
  G.utility i (fun k ↦ (z k).1.1)
    (Function.update (fun j k ↦ (z k).1.2.2 j) i (d (fun k ↦ (z k).2) (fun k ↦ (z k).1.2.2 i)))

/-- In the replacement world, a block deviation is a randomized source deviation. -/
theorem repl_block_le {n : ℕ} (G : Game I (Fin n → Ω) (fun j ↦ Fin n → Act j))
    (hσ : G.Obedient (fun i s ↦ s i) (power P n) (prodRule σ1 n)) (fb : S i → Law (T i))
    (d : (Fin n → T i) → (Fin n → Act i) → (Fin n → Act i)) :
    ∑ z : Fin n → Cell Ω S T Act i, (∏ k, repl C σ1 i fb (z k)) * blockF i G d z ≤
      G.follow (power P n) (prodRule σ1 n) i := by
  have hr := randomized_le_follow G (fun i s ↦ s i) (power P n) (prodRule σ1 n) hσ i
    (fun r α ↦ piLaw (fun k ↦ kappa C σ1 i fb (r k, α k))) d
  refine le_trans (le_of_eq ?_) hr
  rw [payoff_prodRule]
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Ω × Profile S × Profile Act)
    (fun _ ↦ T i)
  refine (Fintype.sum_equiv e _ (fun p ↦ (∏ k, repl C σ1 i fb (e.symm p k)) *
    blockF i G d (e.symm p)) (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun tv _ ↦ ?_
  simp only [repl, prod_mul_distrib, mul_assoc]
  rfl

/-- The Lipschitz condition in cell coordinates. -/
theorem blockF_lip {n : ℕ} (G : Game I (Fin n → Ω) (fun j ↦ Fin n → Act j)) {L : ℝ}
    (hLip : ∀ (k : Fin n) (θ θ' : Fin n → Ω) (a a' : Profile (fun j ↦ Fin n → Act j)),
      a i = a' i → (∀ m, m ≠ k → θ m = θ' m) → (∀ j m, m ≠ k → a j m = a' j m) →
        G.utility i θ a - G.utility i θ' a' ≤ L)
    (d : (Fin n → T i) → (Fin n → Act i) → (Fin n → Act i))
    (y : Fin n → Cell Ω S T Act i) (k : Fin n) (c c' : Cell Ω S T Act i)
    (h : obs i c = obs i c') :
    blockF i G d (Function.update y k c) - blockF i G d (Function.update y k c') ≤ L := by
  have h1 : c.1.2.2 i = c'.1.2.2 i := congrArg (fun o ↦ o.1.2) h
  have h2 : c.2 = c'.2 := congrArg (fun o ↦ o.2) h
  have htv : (fun m ↦ (Function.update y k c m).2) = fun m ↦ (Function.update y k c' m).2 := by
    funext m; by_cases hm : m = k
    · subst hm; simp [h2]
    · simp [Function.update_of_ne hm]
  have hα : (fun m ↦ (Function.update y k c m).1.2.2 i) =
      fun m ↦ (Function.update y k c' m).1.2.2 i := by
    funext m; by_cases hm : m = k
    · subst hm; simp [h1]
    · simp [Function.update_of_ne hm]
  unfold blockF
  rw [htv, hα]
  apply hLip k
  · simp
  · intro m hm; simp [Function.update_of_ne hm]
  · intro j m hm
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, Function.update_of_ne hm]

/-- **Core of Proposition 6.5.** For any coupling `γ` and kernels `g`, the product of the
transported rule reproduces `ω_σ` (`outcome_prodRule_eq`) and every block deviation of player
`i` gains at most `2 C e_i(γ, g_i)`. -/
theorem lipschitz_gain {n : ℕ} (G : Game I (Fin n → Ω) (fun j ↦ Fin n → Act j))
    (hσ : G.Obedient (fun i s ↦ s i) (power P n) (prodRule σ1 n)) {Lip : ℝ} (hL : 0 ≤ Lip)
    (hLip : ∀ (k : Fin n) (θ θ' : Fin n → Ω) (a a' : Profile (fun j ↦ Fin n → Act j)),
      a i = a' i → (∀ m, m ≠ k → θ m = θ' m) → (∀ j m, m ≠ k → a j m = a' j m) →
        G.utility i θ a - G.utility i θ' a' ≤ Lip / n)
    (g : S i → Law (T i)) (fa : Law (Profile Act))
    (d : (Fin n → T i) → (Fin n → Act i) → (Fin n → Act i)) :
    G.deviate (fun i t ↦ t i) (power Q n) (prodRule (C.rule σ1 fa) n) i d -
      G.follow (power Q n) (prodRule (C.rule σ1 fa) n) i ≤ 2 * Lip * simError C i g := by
  have hout : Regret.outcome Q (C.rule σ1 fa) = Regret.outcome P σ1 :=
    funext fun ω ↦ funext fun a ↦ C.rule_preserves_outcome σ1 fa ω a
  have hfol : G.follow (power Q n) (prodRule (C.rule σ1 fa) n) i =
      G.follow (power P n) (prodRule σ1 n) i :=
    payoff_eq_of_outcome _ _ _ _ (outcome_prodRule_eq P Q σ1 _ hout n)
      (fun θ a ↦ G.utility i θ a)
  have hdev : G.deviate (fun i t ↦ t i) (power Q n) (prodRule (C.rule σ1 fa) n) i d =
      ∑ z, (∏ k, actual C σ1 i (z k)) * blockF i G d z :=
    actual_block C σ1 i fa n (fun θ tv aa ↦ G.utility i θ (Function.update aa i (d tv (aa i))))
  have hhyb := hybrid (actual C σ1 i) (repl C σ1 i g) (actual_nonneg C σ1 i)
    (repl_nonneg C σ1 i g) (sum_actual C σ1 i) (sum_repl C σ1 i g) (obs i)
    (marg_repl C σ1 i g) (blockF i G d) (L := Lip / n)
    (fun y k c c' h ↦ blockF_lip i G hLip d y k c c' h)
  have hrep := repl_block_le C σ1 i G hσ g d
  have htv := tv_actual_repl C σ1 i g
  have hn : (n : ℝ) * (Lip / n * tv (actual C σ1 i) (repl C σ1 i g)) ≤
      Lip * tv (actual C σ1 i) (repl C σ1 i g) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp only [CharP.cast_eq_zero, zero_mul]
      exact mul_nonneg hL (tv_nonneg _ _)
    · rw [← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast h.ne')]
  have hm : Lip * tv (actual C σ1 i) (repl C σ1 i g) ≤ Lip * (2 * simError C i g) :=
    mul_le_mul_of_nonneg_left htv hL
  rw [hdev, hfol]
  linarith

end Laws

end Sec63
end PrivateForecast

namespace PrivateForecast
namespace Sec63
open QIS

section Main
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T Act : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, Fintype (Act i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] [∀ i, Nonempty (Act i)]

/-- **Proposition 6.5 (Lipschitz block games).** Let `G` be an `n`-market game (each player
chooses an action in every market) and `σ₁^{⊗ n} ∈ BCE(G, μ^{⊗ n})`. If changing the state and
the other players' actions in one market, with player `i`'s actions held fixed, changes `u_i`
by at most `C/n`, then `ω_σ` has an exact reproduction under `ν^{⊗ n}` whose regret against
every block deviation (any function of the player's whole vector of target signals and
recommendations) is at most `2 C R(μ, ν)`. -/
theorem lipschitz_block_games (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) {n : ℕ} (G : Game I (Fin n → Ω) (fun j ↦ Fin n → Act j))
    (σ1 : Ω → Profile S → Law (Profile Act))
    (hσ : G.Obedient (fun i s ↦ s i) (power P n) (prodRule σ1 n)) {Lip : ℝ} (hL : 0 ≤ Lip)
    (hLip : ∀ (i : I) (k : Fin n) (θ θ' : Fin n → Ω) (a a' : Profile (fun j ↦ Fin n → Act j)),
      a i = a' i → (∀ m, m ≠ k → θ m = θ' m) → (∀ j m, m ≠ k → a j m = a' j m) →
        G.utility i θ a - G.utility i θ' a' ≤ Lip / n) :
    Regret.fixedMinimum G (fun i t ↦ t i) (power Q n)
        (Regret.outcome (power P n) (prodRule σ1 n)) ≤ 2 * Lip * cost P Q ∧
      ∃ τ, Regret.outcome (power Q n) τ = Regret.outcome (power P n) (prodRule σ1 n) ∧
        ∀ i d, G.deviate (fun i t ↦ t i) (power Q n) τ i d - G.follow (power Q n) τ i ≤
          2 * Lip * cost P Q := by
  classical
  let fa : Law (Profile Act) := point (fun i ↦ Classical.arbitrary (Act i))
  have hrep : ∀ C : Coupling P Q, Regret.outcome (power Q n) (prodRule (C.rule σ1 fa) n) =
      Regret.outcome (power P n) (prodRule σ1 n) := fun C ↦
    outcome_prodRule_eq P Q σ1 _ (funext fun ω ↦ funext fun a ↦ C.rule_preserves_outcome σ1 fa ω a) n
  have key : ∀ e ∈ Comparison.free P Q (fun i s ↦ s i) (fun i t ↦ t i),
      Regret.fixedMinimum G (fun i t ↦ t i) (power Q n)
        (Regret.outcome (power P n) (prodRule σ1 n)) ≤ 2 * Lip * e := by
    rintro e ⟨_, C, g, hg⟩
    refine (fixedMinimum_le G _ _ _ (prodRule (C.rule σ1 fa) n) (hrep C)).trans ?_
    rw [Regret.maximum_le_iff]
    intro i d
    exact (lipschitz_gain C σ1 i G hσ hL (hLip i) (g i) fa d).trans
      (mul_le_mul_of_nonneg_left (hg i) (by positivity))
  let C0 := independentCoupling P Q hprior (point (fun i ↦ Classical.arbitrary (T i)))
  have hne := Comparison.free_nonempty P Q (fun i s ↦ s i) (fun i t ↦ t i)
    (fun i ↦ point (Classical.arbitrary (T i))) C0
  have hfm : Regret.fixedMinimum G (fun i t ↦ t i) (power Q n)
      (Regret.outcome (power P n) (prodRule σ1 n)) ≤ 2 * Lip * cost P Q := by
    rw [cost, operational_eq_statistical P Q hprior]
    rcases hL.eq_or_lt with h0 | hpos
    · obtain ⟨e, he⟩ := hne
      have := key e he
      rw [← h0] at this ⊢
      simpa using this
    · have h : Regret.fixedMinimum G (fun i t ↦ t i) (power Q n)
          (Regret.outcome (power P n) (prodRule σ1 n)) / (2 * Lip) ≤
          Comparison.eta P Q (fun i s ↦ s i) (fun i t ↦ t i) :=
        le_csInf hne fun e he ↦ by
          rw [div_le_iff₀ (by positivity)]; linarith [key e he]
      rw [div_le_iff₀ (by positivity)] at h
      linarith
  refine ⟨hfm, ?_⟩
  obtain ⟨τ, hτ, hmin, -⟩ := Regret.fixedMinimum_attained G (fun i t ↦ t i) (power Q n)
    (Regret.outcome (power P n) (prodRule σ1 n)) ⟨prodRule (C0.rule σ1 fa) n, hrep C0⟩
  refine ⟨τ, hτ, fun i d ↦ ?_⟩
  have h1 := Regret.gain_le_maximum G (fun i t ↦ t i) (power Q n) τ i d
  rw [hmin] at h1
  exact h1.trans hfm

/-- Averages of per-market payoffs satisfy the Lipschitz condition with `C = 1`. -/
theorem additive_lipschitz (G : Game I Ω Act) (n : ℕ) (i : I) (k : Fin n)
    (θ θ' : Fin n → Ω) (a a' : Profile (fun j ↦ Fin n → Act j))
    (hθ : ∀ m, m ≠ k → θ m = θ' m) (ha : ∀ j m, m ≠ k → a j m = a' j m) :
    (additive G n).utility i θ a - (additive G n).utility i θ' a' ≤ 1 / n := by
  simp only [additive]
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [← sum_sub_distrib, Finset.sum_eq_single k]
  · linarith [(G.bounded i (θ k) (market a k)).2, (G.bounded i (θ' k) (market a' k)).1]
  · intro m _ hm
    have : market a m = market a' m := funext fun j ↦ ha j m hm
    rw [hθ m hm, this, sub_self]
  · simp

end Main

end Sec63
end PrivateForecast
