module

public import PrivateForecast.AppCApprox

/-!
# Private decision problems

A *decision environment* for the source `P` consists of a game without payoff externalities,
in which player `i`'s payoff `u i θ (a i)` depends only on the state and its own action, together
with a source rule `σ(a | θ, s) = ∏ᵢ bᵢ(aᵢ | sᵢ)` in which every `bᵢ(· | sᵢ)` is supported on
best replies to the posterior given `sᵢ`.

* `oldLaw P i θ x` is the law of `(θ, sᵢ)`, `pairLaw C i θ (x, y)` the law of `(θ, sᵢ, tᵢ)`
  under a coupling, `garbled P i h` the law obtained from `oldLaw` by a kernel
  `h : Sᵢ → Δ(Sᵢ × Tᵢ)`.
* `decError C i = D_i(γ) = inf_h TV(γ̄ᵢ, μ̄ᵢ h)` and `etaDec P Q = inf_γ maxᵢ D_i(γ)`.
* `decMinima P Q` is the set of least regrets over decision environments and
  `decCost P Q = R^dec(μ, ν)` its supremum.

Main results:

* `decRule_obedient`: the source rule of a decision environment is obedient.
* `maximum_rule_le_decError` (the upper-bound half of the decision theorem, and its part (b) in
  the form "every coupling works in every decision environment"): the transported rule
  `τ = Σₛ γ(s | θ, t) σ(· | θ, s)` reproduces `σ` with regret at most `maxᵢ D_i(γ)`.
* `decCost_le_etaDec`: `R^dec ≤ η^dec`; `decCost_le_cost`: `R^dec ≤ R`.
* `decError_le_simError`, `etaDec_le_eta`: `D_i(γ) ≤ e_i(γ, g_i)` and `η^dec ≤ η`.
* `decError_eq_zero_of_condIndep`, `decCost_eq_zero_of_condIndep`: if some coupling makes each
  `tᵢ` conditionally independent of `θ` given `sᵢ`, then `η^dec = R^dec = 0` (the "if" half of
  part (d)).

The matching lower bound `R^dec ≥ η^dec` (a minimax argument), parts (a) and (c) and the "only
if" half of (d) are in `PrivateForecast/AppCDecisionDual.lean` and
`PrivateForecast/AppCDecisionTheorem.lean`.
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Decision
open QIS

/-! ### Product laws -/

section Product
variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]

/-- The product of independent laws, one for each player. -/
def productLaw (p : (i : I) → Law (A i)) : Law ((i : I) → A i) where
  weight a := ∏ i, p i (a i)
  nonneg a := prod_nonneg fun i _ ↦ (p i).nonneg (a i)
  sum_one := by
    unfold mass
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ ↦ (p i).sum_one

/-- Expectation of a function of one coordinate under a product law. -/
theorem expected_prodLaw (p : (i : I) → Law (A i)) (i : I) (f : A i → ℝ) :
    Rows.expected (productLaw p) (fun a ↦ f (a i)) = Rows.expected (p i) f := by
  let g : (j : I) → A j → ℝ := fun j c ↦ p j c * (if h : j = i then f (h ▸ c) else 1)
  have hprod (a : (j : I) → A j) : (∏ j, p j (a j)) * f (a i) = ∏ j, g j (a j) := by
    simp only [g, prod_mul_distrib]
    congr 1
    rw [prod_eq_single i (fun j _ hj ↦ dif_neg hj) (by simp)]
    simp
  have hsum (j : I) : ∑ c, g j c = if j = i then Rows.expected (p i) f else 1 := by
    by_cases hj : j = i
    · subst hj; simp [g, Rows.expected]
    · have := (p j).sum_one
      unfold mass at this
      simp [g, hj, this]
  unfold Rows.expected
  simp only [productLaw]
  calc ∑ a, (∏ j, p j (a j)) * f (a i) = ∑ a : (j : I) → A j, ∏ j, g j (a j) :=
        sum_congr rfl fun a _ ↦ hprod a
    _ = ∏ j, ∑ c, g j c := (Fintype.prod_sum g).symm
    _ = ∑ c, p i c * f c := by
        simp only [hsum]
        rw [prod_eq_single i (fun j _ hj ↦ if_neg hj) (by simp)]
        simp [Rows.expected]

end Product

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]

/-! ### Marginal laws -/

instance instNonemptyLaw {X : Type} [Fintype X] [Nonempty X] : Nonempty (Law X) :=
  ⟨point (Classical.arbitrary X)⟩

/-- The law `μ̄ᵢ` of `(θ, sᵢ)`. -/
def oldLaw (P : Information Ω (Profile S)) (i : I) (θ : Ω) (x : S i) : ℝ :=
  ∑ s, if s i = x then P.weight θ s else 0

/-- The law `γ̄ᵢ` of `(θ, sᵢ, tᵢ)` under a coupling. -/
def pairLaw {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)} (C : Coupling P Q)
    (i : I) (θ : Ω) (z : S i × T i) : ℝ :=
  ∑ s, ∑ t, if s i = z.1 ∧ t i = z.2 then C.weight θ s t else 0

/-- The law `μ̄ᵢ hᵢ` obtained by turning the old signal into a pair with a kernel. -/
def garbled (P : Information Ω (Profile S)) (i : I) (h : S i → Law (S i × T i)) (θ : Ω)
    (z : S i × T i) : ℝ :=
  ∑ x, oldLaw P i θ x * h x z

theorem oldLaw_nonneg (P : Information Ω (Profile S)) (i : I) (θ : Ω) (x : S i) :
    0 ≤ oldLaw P i θ x :=
  sum_nonneg fun s _ ↦ by split_ifs <;> simp [P.nonneg]

/-- Fiberwise summation over the `i`-th coordinate. -/
theorem sum_fiber {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (o : X → Y)
    (w : X → ℝ) (g : Y → ℝ) : ∑ s, w s * g (o s) = ∑ x, (∑ s, if o s = x then w s else 0) * g x := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem sum_weight_mul (P : Information Ω (Profile S)) (i : I) (θ : Ω) (g : S i → ℝ) :
    ∑ s, P.weight θ s * g (s i) = ∑ x, oldLaw P i θ x * g x :=
  sum_fiber (fun s : Profile S ↦ s i) _ g

theorem sum_coupling_mul {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (i : I) (θ : Ω) (g : S i × T i → ℝ) :
    ∑ s, ∑ t, C.weight θ s t * g (s i, t i) = ∑ z, pairLaw C i θ z * g z := by
  rw [← Fintype.sum_prod_type' (f := fun s t ↦ C.weight θ s t * g (s i, t i))]
  refine (sum_fiber (X := Profile S × Profile T) (fun x ↦ (x.1 i, x.2 i))
    (fun x ↦ C.weight θ x.1 x.2) g).trans ?_
  refine sum_congr rfl fun z _ ↦ ?_
  congr 1
  rw [pairLaw, ← Fintype.sum_prod_type']
  refine sum_congr rfl fun x _ ↦ ?_
  obtain ⟨x1, x2⟩ := x; obtain ⟨z1, z2⟩ := z
  simp [Prod.ext_iff]

theorem mass_oldLaw (P : Information Ω (Profile S)) (i : I) :
    ∑ θ, ∑ x, oldLaw P i θ x = 1 := by
  rw [← P.total]
  refine sum_congr rfl fun θ _ ↦ ?_
  have := sum_weight_mul P i θ (fun _ ↦ 1)
  simpa using this.symm

theorem mass_pairLaw {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (i : I) : ∑ θ, ∑ z, pairLaw C i θ z = 1 := by
  rw [← P.total]
  refine sum_congr rfl fun θ _ ↦ ?_
  have := sum_coupling_mul C i θ (fun _ ↦ 1)
  simp only [mul_one] at this
  rw [← this]
  exact sum_congr rfl fun s _ ↦ C.left θ s

theorem mass_garbled (P : Information Ω (Profile S)) (i : I) (h : S i → Law (S i × T i)) :
    ∑ θ, ∑ z, garbled P i h θ z = 1 := by
  rw [← mass_oldLaw P i]
  refine sum_congr rfl fun θ _ ↦ ?_
  unfold garbled
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  have := (h x).sum_one
  unfold mass at this
  rw [← mul_sum, this, mul_one]

/-! ### The statistical error -/

/-- The total variation `TV(γ̄ᵢ, μ̄ᵢ hᵢ)`. -/
def kernelError {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (i : I) (h : S i → Law (S i × T i)) : ℝ :=
  tv (fun p : Ω × (S i × T i) ↦ pairLaw C i p.1 p.2) (fun p ↦ garbled P i h p.1 p.2)

/-- `D_i(γ) = inf_h TV(γ̄ᵢ, μ̄ᵢ hᵢ)`. -/
def decError {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (i : I) : ℝ :=
  ⨅ h : S i → Law (S i × T i), kernelError C i h

theorem kernelError_nonneg {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (i : I) (h : S i → Law (S i × T i)) : 0 ≤ kernelError C i h :=
  tv_nonneg _ _

theorem decError_le {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (i : I) (h : S i → Law (S i × T i)) : decError C i ≤ kernelError C i h :=
  ciInf_le ⟨0, by rintro _ ⟨h, rfl⟩; exact kernelError_nonneg C i h⟩ h

theorem decError_nonneg [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (i : I) : 0 ≤ decError C i :=
  le_ciInf fun h ↦ kernelError_nonneg C i h

variable [Nonempty I]

/-- `η^dec(μ, ν) = inf_γ maxᵢ D_i(γ)`. -/
def etaDec (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) : ℝ :=
  ⨅ C : Coupling P Q, univ.sup' univ_nonempty fun i ↦ decError C i

theorem etaDec_le [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)} (C : Coupling P Q) :
    etaDec P Q ≤ univ.sup' univ_nonempty fun i ↦ decError C i :=
  ciInf_le ⟨0, by
    rintro _ ⟨C, rfl⟩
    exact (decError_nonneg C (Classical.arbitrary I)).trans
      (le_sup' (fun i ↦ decError C i) (mem_univ _))⟩ C

/-! ### Decision environments -/

section Env
variable {A : I → Type} [∀ i, Fintype (A i)]

/-- The game without payoff externalities in which player `i` faces the decision problem
`u i : Ω → A i → [0, 1]`. -/
def decGame (u : (i : I) → Ω → A i → ℝ) (hu : ∀ i θ b, u i θ b ∈ Set.Icc (0 : ℝ) 1) :
    Game I Ω A where
  utility i θ a := u i θ (a i)
  bounded i θ a := hu i θ (a i)

/-- Each player acts independently on its own signal. -/
def decRule (b : (i : I) → S i → Law (A i)) : Ω → Profile S → Law ((i : I) → A i) :=
  fun _ s ↦ productLaw fun i ↦ b i (s i)

/-- Every action in the support of `bᵢ(· | x)` maximizes the expected payoff given `sᵢ = x`. -/
def BestReply (P : Information Ω (Profile S)) (u : (i : I) → Ω → A i → ℝ)
    (b : (i : I) → S i → Law (A i)) : Prop :=
  ∀ i x a, b i x a ≠ 0 → ∀ c, ∑ θ, oldLaw P i θ x * u i θ c ≤ ∑ θ, oldLaw P i θ x * u i θ a

/-- Following `bᵢ` earns, at the old signal `x`, at least the payoff of any fixed action. -/
theorem le_follow_of_bestReply {P : Information Ω (Profile S)} {u : (i : I) → Ω → A i → ℝ}
    {b : (i : I) → S i → Law (A i)} (hb : BestReply P u b) (i : I) (x : S i) (c : A i) :
    ∑ θ, oldLaw P i θ x * u i θ c ≤
      ∑ θ, oldLaw P i θ x * Rows.expected (b i x) (u i θ) := by
  have hone := (b i x).sum_one
  unfold mass at hone
  calc ∑ θ, oldLaw P i θ x * u i θ c
        = ∑ a, b i x a * ∑ θ, oldLaw P i θ x * u i θ c := by rw [← sum_mul, hone, one_mul]
    _ ≤ ∑ a, b i x a * ∑ θ, oldLaw P i θ x * u i θ a := by
        refine sum_le_sum fun a _ ↦ ?_
        by_cases ha : b i x a = 0
        · simp [ha]
        · exact mul_le_mul_of_nonneg_left (hb i x a ha c) ((b i x).nonneg a)
    _ = _ := by
        simp only [Rows.expected, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun θ _ ↦ sum_congr rfl fun a _ ↦ by ring

variable (u : (i : I) → Ω → A i → ℝ) (hu : ∀ i θ b, u i θ b ∈ Set.Icc (0 : ℝ) 1)

theorem expected_update (b : (i : I) → S i → Law (A i)) (s : Profile S) (i : I) (θ : Ω)
    (e : A i → A i) :
    Rows.expected (decRule b θ s)
        (fun a ↦ (decGame u hu).utility i θ (Function.update a i (e (a i)))) =
      Rows.expected (b i (s i)) (fun c ↦ u i θ (e c)) := by
  simp only [decGame, Function.update_self]
  exact expected_prodLaw (fun j ↦ b j (s j)) i (fun c ↦ u i θ (e c))

/-- **The source rule of a decision environment is obedient.** -/
theorem decRule_obedient {P : Information Ω (Profile S)} {b : (i : I) → S i → Law (A i)}
    (hb : BestReply P u b) : (decGame u hu).Obedient (fun i s ↦ s i) P (decRule b) := by
  classical
  intro i r e
  have key (f : A i → A i) :
      ∑ x : Ω × Profile S, (if x.2 i = r then P.weight x.1 x.2 else 0) *
          Rows.expected (decRule b x.1 x.2)
            (fun a ↦ (decGame u hu).utility i x.1 (Function.update a i (f (a i)))) =
        ∑ θ, oldLaw P i θ r * Rows.expected (b i r) (fun c ↦ u i θ (f c)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun θ _ ↦ ?_
    simp only [expected_update, ite_mul, zero_mul, oldLaw, sum_mul]
    refine sum_congr rfl fun s _ ↦ ?_
    split_ifs with h <;> simp [h]
  have h2 : (∑ x : Ω × Profile S, (if x.2 i = r then P.weight x.1 x.2 else 0) *
        Rows.expected (decRule b x.1 x.2) ((decGame u hu).utility i x.1)) =
      ∑ θ, oldLaw P i θ r * Rows.expected (b i r) (fun c ↦ u i θ c) := by
    have := key id
    simp only [id, Function.update_eq_self] at this
    exact this
  have hgoal : ∑ θ, oldLaw P i θ r * Rows.expected (b i r) (fun c ↦ u i θ (e c)) ≤
      ∑ θ, oldLaw P i θ r * Rows.expected (b i r) (fun c ↦ u i θ c) := ?_
  · convert hgoal using 1
    · refine (sum_congr rfl fun x _ ↦ ?_).trans (key e)
      congr 1; split_ifs <;> rfl
    · refine (sum_congr rfl fun x _ ↦ ?_).trans h2
      congr 1; split_ifs <;> rfl
  -- exchange the order of summation and use best replies
  simp only [Rows.expected, mul_sum]
  rw [sum_comm (f := fun θ c ↦ oldLaw P i θ r * (b i r c * u i θ (e c))),
    sum_comm (f := fun θ c ↦ oldLaw P i θ r * (b i r c * u i θ c))]
  refine sum_le_sum fun c _ ↦ ?_
  by_cases hc : b i r c = 0
  · simp [hc]
  · have := hb i r c hc (e c)
    calc ∑ θ, oldLaw P i θ r * (b i r c * u i θ (e c))
          = b i r c * ∑ θ, oldLaw P i θ r * u i θ (e c) := by
            rw [mul_sum]; exact sum_congr rfl fun θ _ ↦ by ring
      _ ≤ b i r c * ∑ θ, oldLaw P i θ r * u i θ c :=
            mul_le_mul_of_nonneg_left this ((b i r).nonneg c)
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun θ _ ↦ by ring

/-! ### Upper bound: every coupling works in every decision environment -/

/-- The gain of any deviation from the transported rule is at most `TV(γ̄ᵢ, μ̄ᵢ hᵢ)`. -/
theorem gain_le_kernelError {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) {b : (i : I) → S i → Law (A i)} (hb : BestReply P u b)
    (fa : Law ((i : I) → A i)) (i : I) (d : T i → A i → A i) (h : S i → Law (S i × T i)) :
    (decGame u hu).deviate (fun i t ↦ t i) Q (C.rule (decRule b) fa) i d -
        (decGame u hu).follow Q (C.rule (decRule b) fa) i ≤ kernelError C i h := by
  -- the deviation payoff, through `(θ, sᵢ, tᵢ)`
  let F : Ω × (S i × T i) → ℝ := fun p ↦ Rows.expected (b i p.2.1) (fun c ↦ u i p.1 (d p.2.2 c))
  have hF (p) : F p ∈ Set.Icc (0 : ℝ) 1 :=
    Rows.expected_mem_unit _ _ fun c ↦ hu i p.1 _
  have hdev : (decGame u hu).deviate (fun i t ↦ t i) Q (C.rule (decRule b) fa) i d =
      ∑ p : Ω × (S i × T i), pairLaw C i p.1 p.2 * F p := by
    unfold Game.deviate
    rw [Coupling.transport_payoff, Fintype.sum_prod_type]
    refine sum_congr rfl fun θ _ ↦ ?_
    rw [← sum_coupling_mul C i θ (fun z ↦ F (θ, z))]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
    rw [expected_update u hu b s i θ (d (t i))]
  -- the follow payoff, through `(θ, sᵢ)`
  let Fol : S i → ℝ := fun x ↦ ∑ θ, oldLaw P i θ x * Rows.expected (b i x) (u i θ)
  have hfol : (decGame u hu).follow Q (C.rule (decRule b) fa) i = ∑ x, Fol x := by
    unfold Game.follow
    rw [Coupling.transport_payoff]
    have (θ : Ω) (s : Profile S) :
        Rows.expected (decRule b θ s) ((decGame u hu).utility i θ) =
          Rows.expected (b i (s i)) (u i θ) := by
      have := expected_update u hu b s i θ id
      simpa [Function.update_eq_self] using this
    simp only [this]
    have hl (θ : Ω) (s : Profile S) : ∑ t, C.weight θ s t * Rows.expected (b i (s i)) (u i θ) =
        P.weight θ s * Rows.expected (b i (s i)) (u i θ) := by rw [← sum_mul, C.left]
    simp only [hl, Fol]
    rw [sum_comm (f := fun x θ ↦ oldLaw P i θ x * Rows.expected (b i x) (u i θ))]
    exact sum_congr rfl fun θ _ ↦ sum_weight_mul P i θ (fun x ↦ Rows.expected (b i x) (u i θ))
  -- the garbled payoff is at most the follow payoff
  have hgar : ∑ p : Ω × (S i × T i), garbled P i h p.1 p.2 * F p ≤ ∑ x, Fol x := by
    have hexp : ∑ p : Ω × (S i × T i), garbled P i h p.1 p.2 * F p =
        ∑ x, ∑ z, h x z * ∑ θ, oldLaw P i θ x * F (θ, z) := by
      rw [Fintype.sum_prod_type]
      calc ∑ θ, ∑ z, garbled P i h θ z * F (θ, z)
            = ∑ θ, ∑ z, ∑ x, oldLaw P i θ x * h x z * F (θ, z) := by
              simp only [garbled, sum_mul]
        _ = ∑ z, ∑ θ, ∑ x, oldLaw P i θ x * h x z * F (θ, z) := sum_comm
        _ = ∑ z, ∑ x, ∑ θ, oldLaw P i θ x * h x z * F (θ, z) :=
              sum_congr rfl fun z _ ↦ sum_comm
        _ = ∑ x, ∑ z, ∑ θ, oldLaw P i θ x * h x z * F (θ, z) := sum_comm
        _ = _ := sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ by
              rw [mul_sum]; exact sum_congr rfl fun θ _ ↦ by ring
    rw [hexp]
    refine sum_le_sum fun x _ ↦ ?_
    have hz : ∀ z : S i × T i, ∑ θ, oldLaw P i θ x * F (θ, z) ≤ Fol x := by
      intro z
      have hone := (b i z.1).sum_one
      unfold mass at hone
      have hre : ∑ θ, oldLaw P i θ x * F (θ, z) =
          ∑ c, b i z.1 c * ∑ θ, oldLaw P i θ x * u i θ (d z.2 c) := by
        simp only [F, Rows.expected, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun c _ ↦ sum_congr rfl fun θ _ ↦ by ring
      rw [hre]
      calc ∑ c, b i z.1 c * ∑ θ, oldLaw P i θ x * u i θ (d z.2 c)
            ≤ ∑ c, b i z.1 c * Fol x := sum_le_sum fun c _ ↦
              mul_le_mul_of_nonneg_left (le_follow_of_bestReply hb i x _) ((b i z.1).nonneg c)
        _ = Fol x := by rw [← sum_mul, hone, one_mul]
    have hone := (h x).sum_one
    unfold mass at hone
    calc ∑ z, h x z * ∑ θ, oldLaw P i θ x * F (θ, z)
          ≤ ∑ z, h x z * Fol x := sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_left (hz z) ((h x).nonneg z)
      _ = Fol x := by rw [← sum_mul, hone, one_mul]
  have hmass : mass (fun p : Ω × (S i × T i) ↦ pairLaw C i p.1 p.2) =
      mass (fun p : Ω × (S i × T i) ↦ garbled P i h p.1 p.2) := by
    unfold mass
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun p ↦ garbled P i h p.1 p.2),
      mass_pairLaw, mass_garbled]
  have htv := test_bound _ _ F hmass (fun p ↦ (hF p).1) (fun p ↦ (hF p).2)
  rw [hdev, hfol]
  unfold kernelError
  linarith

theorem gain_le_decError [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) {b : (i : I) → S i → Law (A i)} (hb : BestReply P u b)
    (fa : Law ((i : I) → A i)) (i : I) (d : T i → A i → A i) :
    (decGame u hu).deviate (fun i t ↦ t i) Q (C.rule (decRule b) fa) i d -
        (decGame u hu).follow Q (C.rule (decRule b) fa) i ≤ decError C i :=
  le_ciInf fun h ↦ gain_le_kernelError u hu C hb fa i d h

/-- **Every coupling works in every decision environment.** The transported rule reproduces
the source outcome, and its regret is at most `maxᵢ D_i(γ)`. -/
theorem maximum_rule_le_decError [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    [∀ i, Nonempty (A i)]
    {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) {b : (i : I) → S i → Law (A i)} (hb : BestReply P u b)
    (fa : Law ((i : I) → A i)) :
    Regret.outcome Q (C.rule (decRule b) fa) = Regret.outcome P (decRule b) ∧
      Regret.maximum (decGame u hu) (fun i t ↦ t i) Q (C.rule (decRule b) fa) ≤
        univ.sup' univ_nonempty fun i ↦ decError C i := by
  refine ⟨funext fun θ ↦ funext fun a ↦ C.rule_preserves_outcome _ fa θ a, ?_⟩
  rw [Regret.maximum_le_iff]
  intro i d
  exact (gain_le_decError u hu C hb fa i d).trans (le_sup' (fun i ↦ decError C i) (mem_univ i))

theorem fixedMinimum_le_decError [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    [∀ i, Nonempty (A i)]
    {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) {b : (i : I) → S i → Law (A i)} (hb : BestReply P u b) :
    Regret.fixedMinimum (decGame u hu) (fun i t ↦ t i) Q (Regret.outcome P (decRule b)) ≤
      univ.sup' univ_nonempty fun i ↦ decError C i := by
  let fa : Law ((i : I) → A i) := point fun i ↦ Classical.arbitrary (A i)
  obtain ⟨hout, hmax⟩ := maximum_rule_le_decError u hu C hb fa
  refine le_trans ?_ hmax
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨τ, _, rfl⟩; exact Regret.maximum_nonneg _ _ _ τ⟩
  · exact ⟨_, hout, rfl⟩

end Env

/-! ### The decision cost -/

/-- Least regrets of all decision environments for `P`. -/
def decMinima (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) : Set ℝ :=
  {r | ∃ (A : I → Type) (hF : (i : I) → Fintype (A i)) (hN : (i : I) → Nonempty (A i)),
    letI := hF
    letI := hN
    ∃ (u : (i : I) → Ω → A i → ℝ) (hu : ∀ i θ b, u i θ b ∈ Set.Icc (0 : ℝ) 1)
      (b : (i : I) → S i → Law (A i)), BestReply P u b ∧
        Regret.fixedMinimum (decGame u hu) (fun i t ↦ t i) Q (Regret.outcome P (decRule b)) = r}

/-- `R^dec(μ, ν)`, the supremum over decision environments of the least regret. -/
def decCost (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) : ℝ :=
  sSup (decMinima P Q)

variable [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

theorem mem_decMinima {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : (i : I) → Ω → A i → ℝ) (hu : ∀ i θ b, u i θ b ∈ Set.Icc (0 : ℝ) 1)
    (b : (i : I) → S i → Law (A i)) (hb : BestReply P u b) :
    Regret.fixedMinimum (decGame u hu) (fun i t ↦ t i) Q (Regret.outcome P (decRule b)) ∈
      decMinima P Q :=
  ⟨A, inferInstance, inferInstance, u, hu, b, hb, rfl⟩

theorem decMinima_nonempty : (decMinima P Q).Nonempty := by
  refine ⟨_, mem_decMinima (A := fun _ : I ↦ Unit) P Q (fun _ _ _ ↦ (0 : ℝ))
    (fun _ _ _ ↦ by simp) (fun _ _ ↦ point ()) ?_⟩
  intro _ _ _ _ _
  exact le_rfl

theorem le_etaDec_of_mem (hprior : P.prior = Q.prior) {r : ℝ} (hr : r ∈ decMinima P Q) :
    r ≤ etaDec P Q := by
  obtain ⟨A, hF, hN, u, hu, b, hb, rfl⟩ := hr
  have : Nonempty (Coupling P Q) :=
    ⟨independentCoupling P Q hprior (point fun i ↦ Classical.arbitrary (T i))⟩
  exact le_ciInf fun C ↦ fixedMinimum_le_decError u hu C hb

/-- **`R^dec ≤ η^dec`.** -/
theorem decCost_le_etaDec (hprior : P.prior = Q.prior) : decCost P Q ≤ etaDec P Q :=
  csSup_le (decMinima_nonempty P Q) fun _ hr ↦ le_etaDec_of_mem P Q hprior hr

/-- **`R^dec ≤ R`**: decision environments are among all games and obedient rules. -/
theorem decCost_le_cost (hprior : P.prior = Q.prior) : decCost P Q ≤ cost P Q := by
  refine csSup_le (decMinima_nonempty P Q) ?_
  rintro _ ⟨A, hF, hN, u, hu, b, hb, rfl⟩
  exact Approx.fixedMinimum_le_cost P Q hprior _ _ (decRule_obedient u hu hb)

theorem bddAbove_decMinima (hprior : P.prior = Q.prior) : BddAbove (decMinima P Q) :=
  ⟨etaDec P Q, fun _ hr ↦ le_etaDec_of_mem P Q hprior hr⟩

theorem decCost_nonneg (hprior : P.prior = Q.prior) : 0 ≤ decCost P Q := by
  obtain ⟨r, A, hF, hN, u, hu, b, hb, rfl⟩ := decMinima_nonempty P Q
  refine le_trans ?_ (le_csSup (bddAbove_decMinima P Q hprior) ⟨A, hF, hN, u, hu, b, hb, rfl⟩)
  have : Nonempty (Coupling P Q) :=
    ⟨independentCoupling P Q hprior (point fun i ↦ Classical.arbitrary (T i))⟩
  refine le_csInf ?_ (by rintro _ ⟨τ, _, rfl⟩; exact Regret.maximum_nonneg _ _ _ τ)
  let C := Classical.arbitrary (Coupling P Q)
  exact ⟨_, _, (maximum_rule_le_decError u hu C hb (point fun i ↦ Classical.arbitrary _)).1, rfl⟩

/-- A decision environment whose least regret reaches an upper bound on `η^dec` pins down
`R^dec`. -/
theorem decCost_eq_of_witness (hprior : P.prior = Q.prior) {A : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : (i : I) → Ω → A i → ℝ) (hu : ∀ i θ b, u i θ b ∈ Set.Icc (0 : ℝ) 1)
    (b : (i : I) → S i → Law (A i)) (hb : BestReply P u b) (C : Coupling P Q) {v : ℝ}
    (hlow : v ≤ Regret.fixedMinimum (decGame u hu) (fun i t ↦ t i) Q
      (Regret.outcome P (decRule b)))
    (hup : ∀ i, decError C i ≤ v) :
    decCost P Q = v ∧ etaDec P Q = v ∧
      Regret.fixedMinimum (decGame u hu) (fun i t ↦ t i) Q (Regret.outcome P (decRule b)) = v := by
  have hη : etaDec P Q ≤ v := (etaDec_le C).trans (sup'_le _ _ fun i _ ↦ hup i)
  have hmem := mem_decMinima P Q u hu b hb
  have hfix := le_etaDec_of_mem P Q hprior hmem
  have hdec : decCost P Q ≤ v := (decCost_le_etaDec P Q hprior).trans hη
  have hge : v ≤ decCost P Q := hlow.trans (le_csSup (bddAbove_decMinima P Q hprior) hmem)
  refine ⟨le_antisymm hdec hge, le_antisymm hη (hlow.trans hfix), le_antisymm ?_ hlow⟩
  exact hfix.trans hη

/-! ### Comparison with the simulation error -/

omit [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
/-- `D_i(γ) ≤ e_i(γ, g_i)`: keep the old signal and draw the new one from `gᵢ`. -/
theorem decError_le_simError {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (i : I) (g : S i → Law (T i)) :
    decError C i ≤ simError C i g := by
  classical
  let h : S i → Law (S i × T i) := fun x ↦
    ⟨fun z ↦ if z.1 = x then g x z.2 else 0, fun z ↦ by split_ifs <;> simp [(g x).nonneg],
      by
        unfold mass
        rw [Fintype.sum_prod_type]
        simpa [mass] using (g x).sum_one⟩
  refine (decError_le C i h).trans ?_
  let m := C.rows (fun s : Profile S ↦ s i) (fun t : Profile T ↦ t i)
  have hpair (θ : Ω) (z : S i × T i) : pairLaw C i θ z = ∑ s, m z.1 z.2 (θ, s) := by
    simp only [pairLaw, m, Coupling.rows]
    refine sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s i = z.1 <;> simp [hs]
  have hgar (θ : Ω) (z : S i × T i) :
      garbled P i h θ z = ∑ s, g z.1 z.2 * Rows.old m z.1 (θ, s) := by
    simp only [garbled, h]
    rw [Finset.sum_eq_single z.1]
    rotate_left
    · intro x _ hx; simp [Ne.symm hx]
    · simp
    show oldLaw P i θ z.1 * (if z.1 = z.1 then g z.1 z.2 else 0) = _
    rw [if_pos rfl, oldLaw, sum_mul]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [C.old_rows]
    by_cases hs : s i = z.1 <;> simp [hs, mul_comm]
  have key : ∑ p : Ω × (S i × T i),
      |∑ s, m p.2.1 p.2.2 (p.1, s) - ∑ s, g p.2.1 p.2.2 * Rows.old m p.2.1 (p.1, s)| ≤
        ∑ x, ∑ y, ∑ q : Ω × Profile S, |m x y q - g x y * Rows.old m x q| := by
    calc _ ≤ ∑ p : Ω × (S i × T i),
          ∑ s, |m p.2.1 p.2.2 (p.1, s) - g p.2.1 p.2.2 * Rows.old m p.2.1 (p.1, s)| :=
          sum_le_sum fun p _ ↦ by rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
      _ = ∑ θ, ∑ x, ∑ y, ∑ s, |m x y (θ, s) - g x y * Rows.old m x (θ, s)| := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ x, ∑ θ, ∑ y, ∑ s, |m x y (θ, s) - g x y * Rows.old m x (θ, s)| := sum_comm
      _ = ∑ x, ∑ y, ∑ θ, ∑ s, |m x y (θ, s) - g x y * Rows.old m x (θ, s)| :=
          sum_congr rfl fun x _ ↦ sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  unfold kernelError simError Rows.distance tv
  simp only [hpair, hgar, ← sum_div]
  exact div_le_div_of_nonneg_right key (by norm_num)

/-! ### Conditional independence -/

omit [Nonempty I] in
/-- If `tᵢ` is conditionally independent of `θ` given `sᵢ` under `γ`, then `D_i(γ) = 0`.
The hypothesis is `γ̄ᵢ(θ, x, y) · μ̄ᵢ(x) = μ̄ᵢ(θ, x) · γ̄ᵢ(x, y)`, with the marginals of
`(sᵢ)` and `(sᵢ, tᵢ)`. -/
theorem decError_eq_zero_of_condIndep {P : Information Ω (Profile S)}
    {Q : Information Ω (Profile T)} (C : Coupling P Q) (i : I)
    (hci : ∀ θ x y, pairLaw C i θ (x, y) * (∑ θ', oldLaw P i θ' x) =
      oldLaw P i θ x * ∑ θ', pairLaw C i θ' (x, y)) : decError C i = 0 := by
  classical
  -- the conditional law of `tᵢ` given `sᵢ = x`
  have hm (x : S i) : ∑ y, ∑ θ', pairLaw C i θ' (x, y) = ∑ θ', oldLaw P i θ' x := by
    rw [sum_comm]
    refine sum_congr rfl fun θ _ ↦ ?_
    simp only [pairLaw, oldLaw]
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sum_comm]
    by_cases hs : s i = x
    · simp only [hs, true_and, ite_true]
      rw [← C.left θ s]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_ite_eq]; simp
    · simp [hs]
  let fallback : Law (T i) := point (Classical.arbitrary (T i))
  let k (x : S i) : Law (T i) := conditional (fun y ↦ ∑ θ', pairLaw C i θ' (x, y))
    (fun y ↦ sum_nonneg fun θ _ ↦ sum_nonneg fun s _ ↦ sum_nonneg fun t _ ↦ by
      split_ifs <;> simp [C.nonneg]) fallback
  let h : S i → Law (S i × T i) := fun x ↦
    ⟨fun z ↦ if z.1 = x then k x z.2 else 0, fun z ↦ by split_ifs <;> simp [(k x).nonneg],
      by
        unfold mass
        rw [Fintype.sum_prod_type]
        simpa [mass] using (k x).sum_one⟩
  have heq (θ : Ω) (z : S i × T i) : pairLaw C i θ z = garbled P i h θ z := by
    obtain ⟨x, y⟩ := z
    simp only [garbled, h]
    rw [Finset.sum_eq_single x (fun x' _ hx ↦ by simp [Ne.symm hx]) (by simp)]
    simp only [ite_true]
    set M := ∑ θ', oldLaw P i θ' x with hM
    by_cases h0 : M = 0
    · -- a null old signal: both sides vanish
      have hθ : oldLaw P i θ x = 0 := by
        have := (sum_eq_zero_iff_of_nonneg fun θ' _ ↦ oldLaw_nonneg P i θ' x).mp h0 θ
          (mem_univ _)
        exact this
      have hp : pairLaw C i θ (x, y) = 0 := by
        have hle : pairLaw C i θ (x, y) ≤ oldLaw P i θ x := by
          have := hm x
          have hsum : ∑ y', pairLaw C i θ (x, y') = oldLaw P i θ x := by
            simp only [pairLaw, oldLaw]
            rw [sum_comm]
            refine sum_congr rfl fun s _ ↦ ?_
            rw [sum_comm]
            by_cases hs : s i = x
            · simp only [hs, true_and, ite_true]
              rw [← C.left θ s]
              refine sum_congr rfl fun t _ ↦ ?_
              rw [Finset.sum_ite_eq]; simp
            · simp [hs]
          rw [← hsum]
          exact single_le_sum (f := fun y' ↦ pairLaw C i θ (x, y'))
            (fun y' _ ↦ sum_nonneg fun s _ ↦ sum_nonneg fun t _ ↦ by
              split_ifs <;> simp [C.nonneg]) (mem_univ y)
        exact le_antisymm (hθ ▸ hle) (sum_nonneg fun s _ ↦ sum_nonneg fun t _ ↦ by
          split_ifs <;> simp [C.nonneg])
      rw [hp, hθ, zero_mul]
    · have hmul := mass_mul_conditional (fun y ↦ ∑ θ', pairLaw C i θ' (x, y))
        (fun y ↦ sum_nonneg fun θ _ ↦ sum_nonneg fun s _ ↦ sum_nonneg fun t _ ↦ by
          split_ifs <;> simp [C.nonneg]) fallback y
      unfold mass at hmul
      rw [hm x] at hmul
      -- `M · k(y | x) = γ̄(x, y)`
      have hk : k x y = (∑ θ', pairLaw C i θ' (x, y)) / M := by
        rw [eq_div_iff h0, mul_comm]; exact hmul
      rw [hk, mul_div_assoc', eq_div_iff h0, hci θ x y]
  have : kernelError C i h = 0 := by
    unfold kernelError tv
    simp [heq]
  exact le_antisymm (this ▸ decError_le C i h) (decError_nonneg C i)

/-- **The "if" half of part (d).** If one coupling makes every new signal conditionally
independent of the state given the old one, then `R^dec = η^dec = 0`. -/
theorem decCost_eq_zero_of_condIndep (hprior : P.prior = Q.prior) (C : Coupling P Q)
    (hci : ∀ i θ x y, pairLaw C i θ (x, y) * (∑ θ', oldLaw P i θ' x) =
      oldLaw P i θ x * ∑ θ', pairLaw C i θ' (x, y)) :
    decCost P Q = 0 ∧ etaDec P Q = 0 := by
  have hz (i : I) := decError_eq_zero_of_condIndep C i (hci i)
  have hη : etaDec P Q ≤ 0 := (etaDec_le C).trans (sup'_le _ _ fun i _ ↦ (hz i).le)
  have hη0 : 0 ≤ etaDec P Q := by
    have : Nonempty (Coupling P Q) := ⟨C⟩
    exact le_ciInf fun C' ↦ (decError_nonneg C' (Classical.arbitrary I)).trans
      (le_sup' (fun i ↦ decError C' i) (mem_univ _))
  refine ⟨le_antisymm ((decCost_le_etaDec P Q hprior).trans hη) (decCost_nonneg P Q hprior),
    le_antisymm hη hη0⟩

end Decision
end PrivateForecast
end
