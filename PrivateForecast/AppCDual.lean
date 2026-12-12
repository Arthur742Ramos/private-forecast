module

public import PrivateForecast.AppCProperties

/-!
# The dual form and the single-player value-loss form

* `dual_le_cost` and `exists_dual_eq_cost`: the dual form of the replication cost. For
  weights `w` on the players and tests `f_i : Θ × S × T_i → [0, 1]`, the examiner's guaranteed
  gap `inf_γ Σ_i w_i (E_{γ_i} f_i - V_i(f_i))` is at most `R`, and some weights and tests attain
  `R`. Here `V_i(f)` is the best value of `f` that player `i` can obtain from its old signal
  alone. `dual_form` combines the two as an `IsGreatest` statement. The "≥" half was already
  `QIS.Duality.strategic_certificate`, which is reused here.
* `SingleAgent.value_loss_le` and `SingleAgent.exists_value_loss_eq`: with one player,
  `R = sup_u (V(u, ν) - V(u, μ))` over finite decision problems with payoffs in `[0, 1]`, and
  the supremum is attained with action set `T`.
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Dual
open QIS

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

/-- `E_{γ_i} f`: the expected score when player `i` reports its new signal. -/
def testValue (C : Coupling P Q) (i : I) (f : (Ω × Profile S × T i → ℝ)) : ℝ :=
  ∑ ω, ∑ s, ∑ t, C.weight ω s t * f (ω, s, t i)

/-- The mass-weighted score of report `z` on the old-signal cell `r` of player `i`. -/
def rowValue (i : I) (f : (Ω × Profile S × T i → ℝ)) (r : S i) (z : T i) : ℝ :=
  ∑ ω, ∑ s, (if s i = r then P.weight ω s else 0) * f (ω, s, z)

/-- `V_i(f) = Σ_{s_i} max_z Σ_{θ, s_{-i}} μ(θ, s) f(θ, s, z)`. -/
def sourceValue (i : I) (f : (Ω × Profile S × T i → ℝ)) : ℝ :=
  ∑ r, univ.sup' univ_nonempty (rowValue P i f r)

/-- The examiner's guaranteed gap for weights `w` and tests `f`. -/
def dualObjective (w : Law I) (f : (i : I) → (Ω × Profile S × T i → ℝ)) : ℝ :=
  sInf (Set.range fun C : Coupling P Q ↦
    ∑ i, w i * (testValue P Q C i (f i) - sourceValue P i (f i)))

omit [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
private theorem sum_rows (i : I) (f : (Ω × Profile S × T i → ℝ)) (F : S i → T i) :
    ∑ r, rowValue P i f r (F r) = ∑ ω, ∑ s, P.weight ω s * f (ω, s, F (s i)) := by
  unfold rowValue
  rw [sum_comm]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

omit [Nonempty I] [∀ i, Nonempty (S i)] in
/-- With an optimal report at every cell, the source value is the payoff of that report. -/
theorem sourceValue_eq (i : I) (f : (Ω × Profile S × T i → ℝ)) (z₀ : S i → T i)
    (hz : ∀ r z, rowValue P i f r z ≤ rowValue P i f r (z₀ r)) :
    sourceValue P i f = ∑ ω, ∑ s, P.weight ω s * f (ω, s, z₀ (s i)) := by
  rw [← sum_rows P i f z₀]
  refine sum_congr rfl fun r _ ↦ le_antisymm ?_ (le_sup' _ (mem_univ _))
  exact sup'_le _ _ fun z _ ↦ hz r z

omit [Nonempty I] [∀ i, Nonempty (S i)] in
theorem exists_opt (i : I) (f : (Ω × Profile S × T i → ℝ)) :
    ∃ z₀ : S i → T i, ∀ r z, rowValue P i f r z ≤ rowValue P i f r (z₀ r) := by
  choose z₀ _ hz using fun r ↦ univ.exists_max_image (rowValue P i f r) univ_nonempty
  exact ⟨z₀, fun r z ↦ hz r z (mem_univ z)⟩

omit [Nonempty I] [∀ i, Nonempty (S i)] in
theorem sourceValue_le_one (i : I) (f : (Ω × Profile S × T i → ℝ))
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) : sourceValue P i f ≤ 1 := by
  obtain ⟨z₀, hz⟩ := exists_opt P i f
  rw [sourceValue_eq P i f z₀ hz, ← P.total]
  exact sum_le_sum fun ω _ ↦ sum_le_sum fun s _ ↦
    (mul_le_mul_of_nonneg_left (hf _).2 (P.nonneg ω s)).trans (by rw [mul_one])

omit [Nonempty I] [∀ i, Nonempty (S i)] in
/-- `E_{γ_i} f - V_i(f) ≤ e_i(γ, g_i)` for every private kernel `g_i`. -/
theorem testValue_sub_le (C : Coupling P Q) (i : I) (f : (Ω × Profile S × T i → ℝ))
    (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) (g : S i → Law (T i)) :
    testValue P Q C i f - sourceValue P i f ≤ simError C i g := by
  classical
  obtain ⟨z₀, hz⟩ := exists_opt P i f
  let m := C.rows (fun s : Profile S ↦ s i) (fun t : Profile T ↦ t i)
  have hold (r : S i) (x : Ω × Profile S) :
      Rows.old m r x = if x.2 i = r then P.weight x.1 x.2 else 0 := by
    show Rows.old (C.rows _ _) r x = _
    rw [C.old_rows]
    split_ifs <;> rfl
  have hrow (r : S i) (z : T i) :
      ∑ x, Rows.old m r x * f (x.1, x.2, z) = rowValue P i f r z := by
    simp only [hold, rowValue, Fintype.sum_prod_type]
  have ht := Rows.transport_test m g (fun r x ↦ f (x.1, x.2, z₀ r))
    (fun _ z x ↦ f (x.1, x.2, z)) (fun _ _ _ ↦ hf _)
    (fun r z ↦ by simp only [hrow]; exact hz r z)
  have hval : Rows.value m (fun _ z x ↦ f (x.1, x.2, z)) = testValue P Q C i f := by
    simp only [m, C.integrate_rows, testValue]
  have hfol : Rows.follows m (fun r x ↦ f (x.1, x.2, z₀ r)) = sourceValue P i f := by
    unfold Rows.follows
    simp only [hrow, sourceValue_eq P i f z₀ hz]
    exact sum_rows P i f z₀
  rw [hval, hfol] at ht
  exact ht

omit [∀ i, Nonempty (S i)] in
theorem dual_bddBelow (w : Law I) (f : (i : I) → (Ω × Profile S × T i → ℝ))
    (hf : ∀ i y, f i y ∈ Set.Icc (0 : ℝ) 1) :
    BddBelow (Set.range fun C : Coupling P Q ↦
      ∑ i, w i * (testValue P Q C i (f i) - sourceValue P i (f i))) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨C, rfl⟩
  have hw := w.sum_one
  unfold mass at hw
  have : ∀ i, -1 ≤ testValue P Q C i (f i) - sourceValue P i (f i) := fun i ↦ by
    have h1 := sourceValue_le_one P i (f i) (hf i)
    have h2 : 0 ≤ testValue P Q C i (f i) := sum_nonneg fun ω _ ↦ sum_nonneg fun s _ ↦
      sum_nonneg fun t _ ↦ mul_nonneg (C.nonneg ω s t) (hf i _).1
    linarith
  calc (-1 : ℝ) = ∑ i, w i * (-1) := by rw [← sum_mul, hw]; ring
    _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (this i) (w.nonneg i)

/-- **Dual form, "≤".** For all weights and tests with values in `[0, 1]`, the examiner's
guaranteed gap is at most `R(μ, ν)`. -/
theorem dual_le_cost (hprior : P.prior = Q.prior) (w : Law I)
    (f : (i : I) → (Ω × Profile S × T i → ℝ)) (hf : ∀ i y, f i y ∈ Set.Icc (0 : ℝ) 1) :
    dualObjective P Q w f ≤ cost P Q := by
  unfold cost
  rw [operational_eq_statistical P Q hprior]
  obtain ⟨C, g, hg⟩ := IndependentProduct.optimal_rows (fun i (s : Profile S) ↦ s i)
    (fun i (t : Profile T) ↦ t i) (independentCoupling P Q hprior uniform) (fun _ ↦ uniform)
  refine (csInf_le (dual_bddBelow P Q w f hf) ⟨C, rfl⟩).trans ?_
  have hw := w.sum_one
  unfold mass at hw
  calc ∑ i, w i * (testValue P Q C i (f i) - sourceValue P i (f i))
      ≤ ∑ i, w i * Comparison.eta P Q (fun i s ↦ s i) (fun i t ↦ t i) :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((testValue_sub_le P Q C i (f i) (hf i) (g i)).trans (hg i)) (w.nonneg i)
    _ = _ := by rw [← sum_mul, hw, one_mul]

/-- **Dual form, attainment.** Some weights and tests guarantee a gap of `R(μ, ν)` against
every coupling. -/
theorem exists_dual_eq_cost (hprior : P.prior = Q.prior) :
    ∃ w : Law I, ∃ f : (i : I) → (Ω × Profile S × T i → ℝ),
      (∀ i y, f i y ∈ Set.Icc (0 : ℝ) 1) ∧ dualObjective P Q w f = cost P Q := by
  classical
  obtain ⟨p, v, z₀, hv, hz, h⟩ := Duality.strategic_certificate P Q (fun i (s : Profile S) ↦ s i)
    (fun i (t : Profile T) ↦ t i) (independentCoupling P Q hprior uniform) (fun _ ↦ uniform)
  have hz' : ∀ i r z, rowValue P i (v i) r z ≤ rowValue P i (v i) r (z₀ i r) := by
    intro i r z
    have e (z : T i) : Duality.sourceRowValue P (fun s : Profile S ↦ s i) (v i) r z =
        rowValue P i (v i) r z := by
      unfold Duality.sourceRowValue rowValue
      refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun s _ ↦ ?_
      congr 1
      split_ifs <;> rfl
    rw [← e, ← e]
    exact hz i r z
  refine ⟨p, v, hv, le_antisymm (dual_le_cost P Q hprior p v hv) ?_⟩
  unfold cost
  rw [operational_eq_statistical P Q hprior]
  refine le_csInf ⟨_, independentCoupling P Q hprior uniform, rfl⟩ ?_
  rintro _ ⟨C, rfl⟩
  refine (h C).trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
  rw [sourceValue_eq P i (v i) (z₀ i) (hz' i)]
  simp only [Duality.decisionGain, testValue]

/-- **Dual form.** `R(μ, ν)` is the largest guaranteed gap over weights and tests. -/
theorem dual_form (hprior : P.prior = Q.prior) :
    IsGreatest {d | ∃ w : Law I, ∃ f : (i : I) → (Ω × Profile S × T i → ℝ),
      (∀ i y, f i y ∈ Set.Icc (0 : ℝ) 1) ∧ d = dualObjective P Q w f} (cost P Q) := by
  obtain ⟨w, f, hf, he⟩ := exists_dual_eq_cost P Q hprior
  exact ⟨⟨w, f, hf, he.symm⟩, by rintro _ ⟨w, f, hf, rfl⟩; exact dual_le_cost P Q hprior w f hf⟩

end Dual

/-! ### One player: the value-loss form -/

namespace SingleAgentValue
open QIS

variable {Ω S T : Type} [Fintype Ω] [Fintype S] [Fintype T] [Nonempty T]
  (P : Information Ω S) (Q : Information Ω T)

/-- The one-player cost `R(μ, ν)`, the player observing the whole signal. -/
abbrev singleCost : ℝ := Comparison.R P Q (fun (_ : Unit) ↦ @id S) (fun (_ : Unit) ↦ @id T)

/-- The value `V(u, μ) = Σ_s max_a Σ_θ μ(θ, s) u(θ, a)` of a decision problem. -/
def value {X A : Type} [Fintype X] [Fintype A] [Nonempty A] (R : Information Ω X)
    (u : Ω → A → ℝ) : ℝ :=
  ∑ x, univ.sup' univ_nonempty fun a ↦ ∑ ω, R.weight ω x * u ω a

omit [Nonempty T] in
private theorem value_ge {X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (R : Information Ω X) (u : Ω → A → ℝ) (F : X → A) :
    ∑ x, ∑ ω, R.weight ω x * u ω (F x) ≤ value R u :=
  sum_le_sum fun x _ ↦ le_sup' (fun a ↦ ∑ ω, R.weight ω x * u ω a) (mem_univ (F x))

omit [Nonempty T] in
private theorem value_eq {X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (R : Information Ω X) (u : Ω → A → ℝ) :
    ∃ F : X → A, value R u = ∑ x, ∑ ω, R.weight ω x * u ω (F x) := by
  choose F _ hF using fun x ↦ univ.exists_max_image (fun a ↦ ∑ ω, R.weight ω x * u ω a)
    univ_nonempty
  exact ⟨F, sum_congr rfl fun x _ ↦ le_antisymm (sup'_le _ _ fun a _ ↦ hF x a (mem_univ a))
    (le_sup' (fun a ↦ ∑ ω, R.weight ω x * u ω a) (mem_univ (F x)))⟩

/-- **One player, value loss "≤".** No finite decision problem with payoffs in `[0, 1]`
gains more than `R(μ, ν)` from `ν` over `μ`. -/
theorem value_loss_le (hprior : P.prior = Q.prior) {A : Type} [Fintype A] [Nonempty A]
    (u : Ω → A → ℝ) (hu : ∀ ω a, u ω a ∈ Set.Icc (0 : ℝ) 1) :
    value Q u - value P u ≤ singleCost P Q := by
  rw [singleCost, SingleAgent.operational_eq_deficiency P Q hprior]
  refine le_csInf ⟨_, fun _ ↦ uniform, rfl⟩ ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨F, hF⟩ := value_eq Q u
  -- the garbled source does no better than the source
  have hgarb : ∑ t, ∑ ω, (∑ s, P.weight ω s * g s t) * u ω (F t) ≤ value P u := by
    calc ∑ t, ∑ ω, (∑ s, P.weight ω s * g s t) * u ω (F t)
        = ∑ s, ∑ t, g s t * ∑ ω, P.weight ω s * u ω (F t) := by
          simp only [sum_mul, mul_sum]
          rw [show (∑ t, ∑ ω, ∑ s, P.weight ω s * g s t * u ω (F t)) =
              ∑ t, ∑ s, ∑ ω, P.weight ω s * g s t * u ω (F t) from
            sum_congr rfl fun t _ ↦ sum_comm]
          rw [sum_comm]
          exact sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ sum_congr rfl fun ω _ ↦ by ring
      _ ≤ ∑ s, ∑ t, g s t * univ.sup' univ_nonempty fun a ↦ ∑ ω, P.weight ω s * u ω a :=
          sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
            (le_sup' (fun a ↦ ∑ ω, P.weight ω s * u ω a) (mem_univ (F t))) ((g s).nonneg t)
      _ = value P u := by
          unfold value
          refine sum_congr rfl fun s _ ↦ ?_
          rw [← sum_mul, show (∑ t, g s t) = 1 from (g s).sum_one, one_mul]
  have hmass : mass (SingleAgent.projected P Q fun s ↦ (g s).weight) = mass (0 : Ω × T → ℝ) := by
    simp only [mass, SingleAgent.projected, Pi.zero_apply, sum_const_zero,
      Fintype.sum_prod_type, sum_sub_distrib]
    have h1 : ∑ ω, ∑ t, Q.weight ω t = 1 := Q.total
    have h2 : ∑ ω, ∑ t, ∑ s, P.weight ω s * g s t = 1 := by
      rw [← P.total]
      refine sum_congr rfl fun ω _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [← mul_sum, show (∑ t, g s t) = 1 from (g s).sum_one, mul_one]
    rw [h1, h2, sub_self]
  have ht := test_bound _ _ (fun y : Ω × T ↦ u y.1 (F y.2)) hmass (fun y ↦ (hu _ _).1)
    (fun y ↦ (hu _ _).2)
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, sub_zero, SingleAgent.projected,
    Fintype.sum_prod_type, sub_mul, sum_sub_distrib] at ht
  rw [hF]
  have hswap : ∑ t, ∑ ω, Q.weight ω t * u ω (F t) = ∑ ω, ∑ t, Q.weight ω t * u ω (F t) :=
    sum_comm
  have hswap' : ∑ t, ∑ ω, (∑ s, P.weight ω s * g s t) * u ω (F t) =
      ∑ ω, ∑ t, (∑ s, P.weight ω s * g s t) * u ω (F t) := sum_comm
  linarith

/-- **One player, value loss, attainment.** A decision problem with action set `T` gains
exactly `R(μ, ν)`. -/
theorem exists_value_loss_eq (hprior : P.prior = Q.prior) :
    ∃ u : Ω → T → ℝ, (∀ ω a, u ω a ∈ Set.Icc (0 : ℝ) 1) ∧
      value Q u - value P u = singleCost P Q := by
  obtain ⟨g, v, z₀, hv, hz, hcert⟩ := SingleAgent.projected_certificate P Q
  refine ⟨fun ω a ↦ v (ω, a), fun ω a ↦ hv _, le_antisymm
    (value_loss_le P Q hprior _ fun ω a ↦ hv _) ?_⟩
  have hdef : singleCost P Q ≤ tv (SingleAgent.projected P Q fun s ↦ (g s).weight) 0 := by
    rw [singleCost, SingleAgent.operational_eq_deficiency P Q hprior]
    exact csInf_le ⟨0, by rintro _ ⟨g', rfl⟩; exact tv_nonneg _ _⟩ ⟨g, rfl⟩
  have hQ : ∑ ω, ∑ t, Q.weight ω t * v (ω, t) ≤ value Q fun ω a ↦ v (ω, a) := by
    rw [sum_comm]; exact value_ge Q (fun ω a ↦ v (ω, a)) id
  have hP : value P (fun ω a ↦ v (ω, a)) = ∑ ω, ∑ s, P.weight ω s * v (ω, z₀ s) := by
    unfold value
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ le_antisymm (sup'_le _ _ fun z _ ↦ hz s z) ?_
    exact le_sup' (fun a ↦ ∑ ω, P.weight ω s * v (ω, a)) (mem_univ (z₀ s))
  linarith

end SingleAgentValue

end PrivateForecast
end
