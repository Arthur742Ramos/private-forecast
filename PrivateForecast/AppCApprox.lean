module

public import PrivateForecast.AppCBCE
public import PrivateForecast.Sec23Product

/-!
# Approximate reproduction

For a game `G` and a source rule `σ`, `approxMinimum G n Q ω_σ ε` is the least regret of a
target rule `τ` whose joint state–action law `ω_τ` is within total variation `ε` of `ω_σ`:
the true infimum over target rules, with the ex-ante regret of deviations that depend on the
player's own target signal and own recommendation (`QIS.Regret.maximum`). The supremum over
finite games and obedient source rules is `approxCost P Q ε`.

* `approxMinimum_attained`: the infimum is attained (compactness).
* `approxMinimum_zero`, `approxCost_zero`: at `ε = 0` they are the exact-reproduction
  quantities `r₀ = QIS.Regret.fixedMinimum` and `R`.
* `fixed_bounds` (fixed game): `max 0 (r₀ - 2ε) ≤ r_ε ≤ (1 - ε) r₀` for `0 ≤ ε ≤ 1`.
* `approxCost_bounds` (supremum over games): `max 0 (R - 2ε) ≤ R_ε ≤ (1 - ε) R`.

The upper bound mixes an optimal exact reproduction with a Bayes correlated equilibrium of the
target structure (`BCE.exists_obedient`). The lower bound corrects a feasible rule by a
maximal coupling of its outcome with `ω_σ` given the state (`correction`).
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Approx
open QIS

/-! ## Total variation between state–action laws -/

section TV
variable {Ω A : Type} [Fintype Ω] [Fintype A]

/-- Total variation between two state–action laws. -/
def outcomeTV (ν ν' : Ω → A → ℝ) : ℝ :=
  tv (fun x : Ω × A ↦ ν x.1 x.2) (fun x ↦ ν' x.1 x.2)

theorem outcomeTV_nonneg (ν ν' : Ω → A → ℝ) : 0 ≤ outcomeTV ν ν' := tv_nonneg _ _

theorem outcomeTV_self (ν : Ω → A → ℝ) : outcomeTV ν ν = 0 := by simp [outcomeTV, tv]

theorem outcomeTV_eq_zero_iff (ν ν' : Ω → A → ℝ) : outcomeTV ν ν' ≤ 0 ↔ ν = ν' := by
  constructor
  · intro h
    have h0 : ∑ x : Ω × A, |ν x.1 x.2 - ν' x.1 x.2| = 0 := by
      have := outcomeTV_nonneg ν ν'
      unfold outcomeTV tv at h this
      linarith
    funext θ a
    have := (sum_eq_zero_iff_of_nonneg (fun x _ ↦ abs_nonneg _)).mp h0 (θ, a) (mem_univ _)
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  · rintro rfl; rw [outcomeTV_self]

/-- Two nonnegative laws of total mass one are within total variation one. -/
theorem outcomeTV_le_one (ν ν' : Ω → A → ℝ) (h0 : ∀ θ a, 0 ≤ ν θ a) (h0' : ∀ θ a, 0 ≤ ν' θ a)
    (h1 : ∑ θ, ∑ a, ν θ a = 1) (h1' : ∑ θ, ∑ a, ν' θ a = 1) : outcomeTV ν ν' ≤ 1 := by
  have e1 : ∑ x : Ω × A, ν x.1 x.2 = 1 := by rw [Fintype.sum_prod_type]; exact h1
  have e2 : ∑ x : Ω × A, ν' x.1 x.2 = 1 := by rw [Fintype.sum_prod_type]; exact h1'
  have : ∑ x : Ω × A, |ν x.1 x.2 - ν' x.1 x.2| ≤ ∑ x : Ω × A, (ν x.1 x.2 + ν' x.1 x.2) :=
    sum_le_sum fun x _ ↦ (abs_sub _ _).trans (by
      rw [abs_of_nonneg (h0 _ _), abs_of_nonneg (h0' _ _)])
  rw [sum_add_distrib, e1, e2] at this
  unfold outcomeTV tv
  linarith

end TV

/-! ## The maximal coupling of two state–action laws given the state -/

section Maximal
variable {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
  (p q : Ω → A → ℝ)

/-- Common part `min(p, q)`. -/
def common (θ : Ω) (a : A) : ℝ := min (p θ a) (q θ a)

/-- Excess mass of `p` over the common part, given the state. -/
def excess (θ : Ω) : ℝ := ∑ a, (p θ a - common p q θ a)

/-- The maximal coupling `M(θ, a', a)` of `p(θ, ·)` and `q(θ, ·)`. -/
def maxCpl (θ : Ω) (a' a : A) : ℝ :=
  (if a' = a then common p q θ a else 0) +
    (p θ a' - common p q θ a') * (q θ a - common p q θ a) / excess p q θ

variable {p q}

theorem common_le_left (θ a) : common p q θ a ≤ p θ a := min_le_left _ _
theorem common_le_right (θ a) : common p q θ a ≤ q θ a := min_le_right _ _

theorem excess_nonneg (θ : Ω) : 0 ≤ excess p q θ :=
  sum_nonneg fun a _ ↦ sub_nonneg.mpr (common_le_left θ a)

theorem excess_eq_right (hm : ∀ θ, ∑ a, p θ a = ∑ a, q θ a) (θ : Ω) :
    ∑ a, (q θ a - common p q θ a) = excess p q θ := by
  simp only [excess, sum_sub_distrib, hm]

theorem maxCpl_nonneg (hp : ∀ θ a, 0 ≤ p θ a) (hq : ∀ θ a, 0 ≤ q θ a) (θ a' a) :
    0 ≤ maxCpl p q θ a' a := by
  unfold maxCpl
  refine add_nonneg ?_ (div_nonneg (mul_nonneg (sub_nonneg.mpr (common_le_left θ a'))
    (sub_nonneg.mpr (common_le_right θ a))) (excess_nonneg θ))
  split_ifs
  · exact le_min (hp θ a) (hq θ a)
  · exact le_rfl

private theorem zero_of_excess_zero (θ : Ω) (h : excess p q θ = 0) (a : A) :
    p θ a - common p q θ a = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun a _ ↦ sub_nonneg.mpr (common_le_left θ a))).mp h a (mem_univ a)

theorem maxCpl_left (hm : ∀ θ, ∑ a, p θ a = ∑ a, q θ a) (θ : Ω) (a' : A) :
    ∑ a, maxCpl p q θ a' a = p θ a' := by
  unfold maxCpl
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _), ← sum_div, ← mul_sum,
    excess_eq_right hm]
  by_cases h : excess p q θ = 0
  · have h' := zero_of_excess_zero θ h a'
    rw [h']; simp only [zero_mul, zero_div, add_zero]; linarith
  · rw [mul_div_assoc, div_self h]; ring

theorem maxCpl_right (hm : ∀ θ, ∑ a, p θ a = ∑ a, q θ a) (θ : Ω) (a : A) :
    ∑ a', maxCpl p q θ a' a = q θ a := by
  unfold maxCpl
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), ← sum_div, ← sum_mul]
  change common p q θ a + excess p q θ * _ / _ = _
  by_cases h : excess p q θ = 0
  · have h' : q θ a - common p q θ a = 0 := by
      have hs := excess_eq_right hm θ
      rw [h] at hs
      exact (sum_eq_zero_iff_of_nonneg (fun a _ ↦ sub_nonneg.mpr (common_le_right θ a))).mp
        hs a (mem_univ a)
    rw [h]; simp only [zero_mul, zero_div, add_zero]; linarith
  · rw [mul_comm, mul_div_assoc, div_self h]; ring

theorem common_le_maxCpl (hp : ∀ θ a, 0 ≤ p θ a) (hq : ∀ θ a, 0 ≤ q θ a) (θ : Ω) (a : A) :
    common p q θ a ≤ maxCpl p q θ a a := by
  unfold maxCpl
  rw [if_pos rfl]
  have := div_nonneg (mul_nonneg (sub_nonneg.mpr (common_le_left (p := p) (q := q) θ a))
    (sub_nonneg.mpr (common_le_right (p := p) (q := q) θ a))) (excess_nonneg (p := p) (q := q) θ)
  linarith

/-- The probability that the coupled draws differ is at most the total variation. -/
theorem sum_off_diag_le (hp : ∀ θ a, 0 ≤ p θ a) (hq : ∀ θ a, 0 ≤ q θ a)
    (hm : ∀ θ, ∑ a, p θ a = ∑ a, q θ a) :
    ∑ θ, ∑ a, (p θ a - maxCpl p q θ a a) ≤ outcomeTV p q := by
  have h1 : ∑ θ, ∑ a, (p θ a - maxCpl p q θ a a) ≤ ∑ θ, ∑ a, (p θ a - common p q θ a) :=
    sum_le_sum fun θ _ ↦ sum_le_sum fun a _ ↦ by linarith [common_le_maxCpl hp hq θ a]
  have h2 : ∑ θ, ∑ a, (p θ a - common p q θ a) = ∑ x : Ω × A, max (p x.1 x.2 - q x.1 x.2) 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun θ _ ↦ sum_congr rfl fun a _ ↦ ?_
    unfold common
    rcases le_total (p θ a) (q θ a) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
  rw [h2, positive_gap_eq_tv] at h1
  · exact h1
  · simp only [mass, Fintype.sum_prod_type, hm]

end Maximal

/-! ## Correcting a rule to reproduce an outcome exactly -/

section Correction
variable {Ω T A : Type} [Fintype Ω] [Fintype T] [Fintype A]

theorem outcome_row_mass (Q : Information Ω T) (τ : Ω → T → Law A) (θ : Ω) :
    ∑ a, Regret.outcome Q τ θ a = Q.prior θ := by
  unfold Regret.outcome Information.prior mass
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← mul_sum]
  have := (τ θ t).sum_one
  unfold mass at this
  rw [this, mul_one]

theorem outcome_total (Q : Information Ω T) (τ : Ω → T → Law A) :
    ∑ θ, ∑ a, Regret.outcome Q τ θ a = 1 := by
  simp only [outcome_row_mass, Information.prior, mass, Q.total]

theorem outcome_nonneg (Q : Information Ω T) (τ : Ω → T → Law A) (θ : Ω) (a : A) :
    0 ≤ Regret.outcome Q τ θ a :=
  sum_nonneg fun t _ ↦ mul_nonneg (Q.nonneg θ t) ((τ θ t).nonneg a)

theorem mix_diff (w : A → ℝ) (k : A → A → ℝ) (hk : ∀ a', ∑ a, k a' a = 1) (v : A → ℝ) :
    ∑ a, (∑ a', w a' * k a' a) * v a - ∑ a, w a * v a =
      ∑ a', w a' * ∑ a, k a' a * (v a - v a') := by
  have e1 : ∑ a, (∑ a', w a' * k a' a) * v a = ∑ a', ∑ a, w a' * (k a' a * v a) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have e2 : ∑ a', ∑ a, w a' * (k a' a * v a') = ∑ a, w a * v a :=
    sum_congr rfl fun a' _ ↦ by rw [← mul_sum, ← sum_mul, hk, one_mul]
  rw [e1, ← e2, ← sum_sub_distrib]
  refine sum_congr rfl fun a' _ ↦ ?_
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun a _ ↦ by ring

/-- **Correction.** Any target rule `τ'` can be turned into a rule `τ` whose outcome is
exactly `q`, changing the expected value of every payoff with values in `[0, 1]` by at most
the total variation between `ω_{τ'}` and `q`. -/
theorem correction (Q : Information Ω T) (τ' : Ω → T → Law A) (q : Ω → A → ℝ)
    (hq : ∀ θ a, 0 ≤ q θ a) (hmass : ∀ θ, ∑ a, q θ a = Q.prior θ) :
    ∃ τ : Ω → T → Law A, Regret.outcome Q τ = q ∧
      ∀ v : Ω → T → A → ℝ, (∀ θ t a, v θ t a ∈ Set.Icc (0 : ℝ) 1) →
        |payoff Q τ v - payoff Q τ' v| ≤ outcomeTV (Regret.outcome Q τ') q := by
  classical
  set p := Regret.outcome Q τ'
  have hp : ∀ θ a, 0 ≤ p θ a := outcome_nonneg Q τ'
  have hm : ∀ θ, ∑ a, p θ a = ∑ a, q θ a := fun θ ↦ by rw [outcome_row_mass, hmass]
  let M := maxCpl p q
  have hM : ∀ θ a', ∀ a, 0 ≤ M θ a' a := maxCpl_nonneg hp hq
  have hMm : ∀ θ a', mass (M θ a') = p θ a' := fun θ a' ↦ maxCpl_left hm θ a'
  let κ : Ω → A → Law A := fun θ a' ↦ conditional (M θ a') (hM θ a') (point a')
  have hκ : ∀ θ a' a, p θ a' * κ θ a' a = M θ a' a := fun θ a' a ↦ by
    rw [← hMm]; exact mass_mul_conditional _ _ _ _
  let τ : Ω → T → Law A := fun θ t ↦ mixLaw (fun a' ↦ τ' θ t a') ((τ' θ t).nonneg)
    ((τ' θ t).sum_one) (κ θ)
  have hτ (θ t a) : τ θ t a = ∑ a', τ' θ t a' * κ θ a' a := rfl
  have hκ1 (θ a') : ∑ a, κ θ a' a = 1 := (κ θ a').sum_one
  refine ⟨τ, ?_, fun v hv ↦ ?_⟩
  · funext θ a
    simp only [Regret.outcome, hτ, mul_sum]
    rw [sum_comm]
    calc ∑ a', ∑ t, Q.weight θ t * (τ' θ t a' * κ θ a' a)
        = ∑ a', p θ a' * κ θ a' a := by
          refine sum_congr rfl fun a' _ ↦ ?_
          simp only [p, Regret.outcome, sum_mul]
          exact sum_congr rfl fun t _ ↦ by ring
      _ = q θ a := by simp only [hκ]; exact maxCpl_right hm θ a
  · -- difference of payoffs, written with the original draw `a'` and the corrected draw `a`
    have hdiff : payoff Q τ v - payoff Q τ' v = ∑ θ, ∑ t, Q.weight θ t * ∑ a', τ' θ t a' *
        ∑ a, κ θ a' a * (v θ t a - v θ t a') := by
      simp only [payoff, Rows.expected, ← sum_sub_distrib, ← mul_sub]
      refine sum_congr rfl fun θ _ ↦ sum_congr rfl fun t _ ↦ ?_
      congr 1
      rw [sum_sub_distrib]
      exact mix_diff (fun a' ↦ τ' θ t a') (fun a' a ↦ κ θ a' a) (hκ1 θ) (v θ t)
    have hrow (θ : Ω) (t : T) (a' : A) :
        |∑ a, κ θ a' a * (v θ t a - v θ t a')| ≤ 1 - κ θ a' a' := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a, |κ θ a' a * (v θ t a - v θ t a')|
          ≤ ∑ a, (κ θ a' a - if a' = a then κ θ a' a else 0) := by
            refine sum_le_sum fun a _ ↦ ?_
            split_ifs with h
            · subst h; simp
            · rw [abs_mul, abs_of_nonneg ((κ θ a').nonneg a), sub_zero]
              have : |v θ t a - v θ t a'| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith [(hv θ t a).1, (hv θ t a).2,
                  (hv θ t a').1, (hv θ t a').2]
              nlinarith [(κ θ a').nonneg a]
        _ = 1 - κ θ a' a' := by rw [sum_sub_distrib, hκ1, sum_ite_eq, if_pos (mem_univ _)]
    rw [hdiff]
    calc |∑ θ, ∑ t, Q.weight θ t * ∑ a', τ' θ t a' * ∑ a, κ θ a' a * (v θ t a - v θ t a')|
        ≤ ∑ θ, ∑ t, Q.weight θ t * ∑ a', τ' θ t a' * (1 - κ θ a' a') := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun θ _ ↦ ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (Q.nonneg θ t)]
          refine mul_le_mul_of_nonneg_left ?_ (Q.nonneg θ t)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a' _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg ((τ' θ t).nonneg a')]
          exact mul_le_mul_of_nonneg_left (hrow θ t a') ((τ' θ t).nonneg a')
      _ = ∑ θ, ∑ a', (p θ a' - maxCpl p q θ a' a') := by
          refine sum_congr rfl fun θ _ ↦ ?_
          have e : ∀ a', p θ a' - maxCpl p q θ a' a' =
              ∑ t, Q.weight θ t * (τ' θ t a' * (1 - κ θ a' a')) := by
            intro a'
            rw [show maxCpl p q θ a' a' = p θ a' * κ θ a' a' from (hκ θ a' a').symm]
            simp only [p, Regret.outcome, sum_mul, mul_sub, mul_one, ← sum_sub_distrib]
            exact sum_congr rfl fun t _ ↦ by ring
          rw [sum_congr rfl fun a' _ ↦ e a', sum_comm]
          simp only [mul_sum]
      _ ≤ outcomeTV p q := sum_off_diag_le hp hq hm

end Correction

/-! ## Fixed game -/

section Fixed
variable {I Ω S T : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω] [Fintype S]
  [Fintype T] {New : I → Type} [∀ i, Fintype (New i)]
  {Act : I → Type} [∀ i, Fintype (Act i)] [∀ i, Nonempty (Act i)]

/-- `r_ε`: the least regret of a target rule whose state–action law is within total variation
`ε` of the prescribed outcome `ν`. -/
def approxMinimum (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (ν : Ω → Profile Act → ℝ) (ε : ℝ) : ℝ :=
  sInf {v | ∃ τ, outcomeTV (Regret.outcome Q τ) ν ≤ ε ∧ Regret.maximum G n Q τ = v}

private def arrayOutcome (Q : Information Ω T) (w : Ω → T → Profile Act → ℝ) (θ : Ω)
    (a : Profile Act) : ℝ := ∑ t, Q.weight θ t * w θ t a

private def arrayPayoff (Q : Information Ω T) (w : Ω → T → Profile Act → ℝ)
    (u : Ω → T → Profile Act → ℝ) : ℝ := ∑ ω, ∑ t, Q.weight ω t * ∑ a, w ω t a * u ω t a

private def arrayMaximum (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (w : Ω → T → Profile Act → ℝ) : ℝ := by
  classical
  exact univ.sup' univ_nonempty fun i ↦ univ.sup' univ_nonempty fun d : New i → Act i → Act i ↦
    arrayPayoff Q w (fun ω t a ↦ G.utility i ω (Function.update a i (d (n i t) (a i)))) -
      arrayPayoff Q w (fun ω _ a ↦ G.utility i ω a)

private theorem continuous_arrayMaximum (G : Game I Ω Act) (n : (i : I) → T → New i)
    (Q : Information Ω T) : Continuous (arrayMaximum G n Q) := by
  classical
  unfold arrayMaximum
  apply Continuous.finset_sup'_apply
  intro i _
  apply Continuous.finset_sup'_apply
  intro d _
  unfold arrayPayoff
  fun_prop

private def feasible (Q : Information Ω T) (ν : Ω → Profile Act → ℝ) (ε : ℝ) :
    Set (Ω → T → Profile Act → ℝ) :=
  {w | (∀ ω t, w ω t ∈ Duality.weightSimplex (Profile Act)) ∧
    outcomeTV (arrayOutcome Q w) ν ≤ ε}

private theorem compact_feasible (Q : Information Ω T) (ν : Ω → Profile Act → ℝ) (ε : ℝ) :
    IsCompact (feasible (Act := Act) Q ν ε) := by
  have hk : IsCompact {w : Ω → T → Profile Act → ℝ |
      ∀ ω t, w ω t ∈ Duality.weightSimplex (Profile Act)} := by
    simpa [Set.pi] using isCompact_univ_pi (fun _ : Ω ↦
      isCompact_univ_pi (fun _ : T ↦ Duality.isCompact_weightSimplex (I := Profile Act)))
  have hc : IsClosed {w : Ω → T → Profile Act → ℝ | outcomeTV (arrayOutcome Q w) ν ≤ ε} := by
    apply isClosed_le _ continuous_const
    unfold outcomeTV tv arrayOutcome
    fun_prop
  exact hk.inter_right hc

private theorem arrayMaximum_eq (G : Game I Ω Act) (n : (i : I) → T → New i)
    (Q : Information Ω T) (τ : Ω → T → Law (Profile Act)) :
    arrayMaximum G n Q (fun ω t ↦ (τ ω t).weight) = Regret.maximum G n Q τ := rfl

private theorem arrayOutcome_eq (Q : Information Ω T) (τ : Ω → T → Law (Profile Act)) :
    arrayOutcome Q (fun ω t ↦ (τ ω t).weight) = Regret.outcome Q τ := rfl

theorem approxMinimum_le (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (ν : Ω → Profile Act → ℝ) {ε : ℝ} (τ : Ω → T → Law (Profile Act))
    (hτ : outcomeTV (Regret.outcome Q τ) ν ≤ ε) :
    approxMinimum G n Q ν ε ≤ Regret.maximum G n Q τ :=
  csInf_le ⟨0, by rintro _ ⟨τ', _, rfl⟩; exact Regret.maximum_nonneg G n Q τ'⟩ ⟨τ, hτ, rfl⟩

theorem le_approxMinimum (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (ν : Ω → Profile Act → ℝ) {ε : ℝ}
    (hne : ∃ τ : Ω → T → Law (Profile Act), outcomeTV (Regret.outcome Q τ) ν ≤ ε) (b : ℝ)
    (h : ∀ τ, outcomeTV (Regret.outcome Q τ) ν ≤ ε → b ≤ Regret.maximum G n Q τ) :
    b ≤ approxMinimum G n Q ν ε := by
  obtain ⟨τ₀, h₀⟩ := hne
  exact le_csInf ⟨_, τ₀, h₀, rfl⟩ (by rintro _ ⟨τ, hτ, rfl⟩; exact h τ hτ)

theorem approxMinimum_nonneg (G : Game I Ω Act) (n : (i : I) → T → New i)
    (Q : Information Ω T) (ν : Ω → Profile Act → ℝ) {ε : ℝ}
    (hne : ∃ τ : Ω → T → Law (Profile Act), outcomeTV (Regret.outcome Q τ) ν ≤ ε) :
    0 ≤ approxMinimum G n Q ν ε :=
  le_approxMinimum G n Q ν hne 0 fun τ _ ↦ Regret.maximum_nonneg G n Q τ

/-- **Existence.** Whenever some target rule is within `ε`, a least-regret one exists. -/
theorem approxMinimum_attained (G : Game I Ω Act) (n : (i : I) → T → New i)
    (Q : Information Ω T) (ν : Ω → Profile Act → ℝ) {ε : ℝ}
    (hne : ∃ τ : Ω → T → Law (Profile Act), outcomeTV (Regret.outcome Q τ) ν ≤ ε) :
    ∃ τ, outcomeTV (Regret.outcome Q τ) ν ≤ ε ∧
      Regret.maximum G n Q τ = approxMinimum G n Q ν ε ∧
      ∀ τ', outcomeTV (Regret.outcome Q τ') ν ≤ ε →
        Regret.maximum G n Q τ ≤ Regret.maximum G n Q τ' := by
  obtain ⟨τ₀, hτ₀⟩ := hne
  have mem (τ : Ω → T → Law (Profile Act)) (h : outcomeTV (Regret.outcome Q τ) ν ≤ ε) :
      (fun ω t ↦ (τ ω t).weight) ∈ feasible Q ν ε :=
    ⟨fun ω t ↦ ⟨(τ ω t).nonneg, (τ ω t).sum_one⟩, by rw [arrayOutcome_eq]; exact h⟩
  obtain ⟨w, hw, hmin⟩ := (compact_feasible Q ν ε).exists_isMinOn ⟨_, mem τ₀ hτ₀⟩
    (continuous_arrayMaximum G n Q).continuousOn
  let τ (ω t) : Law (Profile Act) := ⟨w ω t, (hw.1 ω t).1, (hw.1 ω t).2⟩
  have hτ : outcomeTV (Regret.outcome Q τ) ν ≤ ε := hw.2
  have hle (τ' : Ω → T → Law (Profile Act)) (h' : outcomeTV (Regret.outcome Q τ') ν ≤ ε) :
      Regret.maximum G n Q τ ≤ Regret.maximum G n Q τ' := hmin (mem τ' h')
  refine ⟨τ, hτ, le_antisymm ?_ (approxMinimum_le G n Q ν τ hτ), hle⟩
  exact le_approxMinimum G n Q ν ⟨τ₀, hτ₀⟩ _ hle

/-- At zero tolerance, `r₀` is the exact-reproduction minimum of the companion library. -/
theorem approxMinimum_zero (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (ν : Ω → Profile Act → ℝ) :
    approxMinimum G n Q ν 0 = Regret.fixedMinimum G n Q ν := by
  unfold approxMinimum Regret.fixedMinimum
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, outcomeTV_eq_zero_iff]

/-- A payoff difference changes by at most `2 c` when each of two payoffs changes by `c`. -/
private theorem gain_le_of_close (Q : Information Ω T) (τ τ' : Ω → T → Law (Profile Act))
    (c : ℝ) (hc : ∀ v : Ω → T → Profile Act → ℝ, (∀ θ t a, v θ t a ∈ Set.Icc (0 : ℝ) 1) →
      |payoff Q τ v - payoff Q τ' v| ≤ c) (G : Game I Ω Act) (n : (i : I) → T → New i)
    (i : I) (d : New i → Act i → Act i) :
    G.deviate n Q τ i d - G.follow Q τ i ≤ G.deviate n Q τ' i d - G.follow Q τ' i + 2 * c := by
  have h1 := hc (fun ω t a ↦ G.utility i ω (Function.update a i (d (n i t) (a i))))
    (fun _ _ _ ↦ G.bounded _ _ _)
  have h2 := hc (fun ω _ a ↦ G.utility i ω a) (fun _ _ _ ↦ G.bounded _ _ _)
  have := (abs_le.mp h1).2
  have := (abs_le.mp h2).1
  unfold Game.deviate Game.follow
  linarith

/-- **Lower bound of the approximate-reproduction theorem (fixed game).** -/
theorem fixedMinimum_le_add (G : Game I Ω Act) (n : (i : I) → T → New i)
    (Q : Information Ω T) (ν : Ω → Profile Act → ℝ) (hν : ∀ θ a, 0 ≤ ν θ a)
    (hmass : ∀ θ, ∑ a, ν θ a = Q.prior θ) {ε : ℝ}
    (hne : ∃ τ : Ω → T → Law (Profile Act), outcomeTV (Regret.outcome Q τ) ν ≤ ε) :
    Regret.fixedMinimum G n Q ν - 2 * ε ≤ approxMinimum G n Q ν ε := by
  refine le_approxMinimum G n Q ν hne _ fun τ' hτ' ↦ ?_
  obtain ⟨τ, hout, hclose⟩ := correction Q τ' ν hν hmass
  have hmin : Regret.fixedMinimum G n Q ν ≤ Regret.maximum G n Q τ :=
    csInf_le ⟨0, by rintro _ ⟨τ'', _, rfl⟩; exact Regret.maximum_nonneg G n Q τ''⟩ ⟨τ, hout, rfl⟩
  have hgain : Regret.maximum G n Q τ ≤ Regret.maximum G n Q τ' + 2 * ε := by
    rw [Regret.maximum_le_iff]
    intro i d
    have := gain_le_of_close Q τ τ' _ (fun v hv ↦ (hclose v hv).trans hτ') G n i d
    linarith [Regret.gain_le_maximum G n Q τ' i d]
  linarith

/-- Mixture of two rules. -/
def mixRule (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (τ ρ : Ω → T → Law (Profile Act)) :
    Ω → T → Law (Profile Act) := fun θ t ↦
  ⟨fun a ↦ (1 - x) * τ θ t a + x * ρ θ t a,
    fun a ↦ add_nonneg (mul_nonneg (by linarith) ((τ θ t).nonneg a))
      (mul_nonneg hx0 ((ρ θ t).nonneg a)),
    by
      have h1 := (τ θ t).sum_one
      have h2 := (ρ θ t).sum_one
      unfold mass at *
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1, h2]; ring⟩

theorem payoff_mixRule (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (τ ρ : Ω → T → Law (Profile Act))
    (Q : Information Ω T) (v : Ω → T → Profile Act → ℝ) :
    payoff Q (mixRule x hx0 hx1 τ ρ) v = (1 - x) * payoff Q τ v + x * payoff Q ρ v := by
  simp only [payoff, Rows.expected, mixRule, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- **Upper bound of the approximate-reproduction theorem (fixed game).** -/
theorem approxMinimum_le_mul (G : Game I Ω Act) (n : (i : I) → T → New i)
    (Q : Information Ω T) (ν : Ω → Profile Act → ℝ)
    (hrep : ∃ τ : Ω → T → Law (Profile Act), Regret.outcome Q τ = ν) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1) :
    approxMinimum G n Q ν ε ≤ (1 - ε) * Regret.fixedMinimum G n Q ν := by
  classical
  obtain ⟨τ₀, hτ₀, hmin, -⟩ := Regret.fixedMinimum_attained G n Q ν hrep
  obtain ⟨ρ, hρ⟩ := BCE.exists_obedient G n Q
  let τ := mixRule ε h0 h1 τ₀ ρ
  have hout : Regret.outcome Q τ = fun θ a ↦
      (1 - ε) * Regret.outcome Q τ₀ θ a + ε * Regret.outcome Q ρ θ a := by
    funext θ a
    simp only [Regret.outcome, τ, mixRule, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have htv : outcomeTV (Regret.outcome Q τ) ν ≤ ε := by
    rw [hout, ← hτ₀]
    have e : outcomeTV (fun θ a ↦ (1 - ε) * Regret.outcome Q τ₀ θ a +
        ε * Regret.outcome Q ρ θ a) (Regret.outcome Q τ₀) =
        ε * outcomeTV (Regret.outcome Q ρ) (Regret.outcome Q τ₀) := by
      unfold outcomeTV
      rw [← tv_scale _ _ h0]
      unfold tv
      congr 1
      exact sum_congr rfl fun x _ ↦ by ring_nf
    rw [e]
    calc ε * outcomeTV (Regret.outcome Q ρ) (Regret.outcome Q τ₀) ≤ ε * 1 :=
          mul_le_mul_of_nonneg_left (outcomeTV_le_one _ _ (outcome_nonneg Q ρ)
            (outcome_nonneg Q τ₀) (outcome_total Q ρ) (outcome_total Q τ₀)) h0
      _ = ε := mul_one ε
  refine (approxMinimum_le G n Q ν τ htv).trans ?_
  rw [Regret.maximum_le_iff]
  intro i d
  have hg : G.deviate n Q τ i d - G.follow Q τ i =
      (1 - ε) * (G.deviate n Q τ₀ i d - G.follow Q τ₀ i) +
        ε * (G.deviate n Q ρ i d - G.follow Q ρ i) := by
    simp only [Game.deviate, Game.follow, τ, payoff_mixRule]; ring
  rw [hg, ← hmin]
  have := Regret.gain_le_maximum G n Q τ₀ i d
  have := hρ i d
  nlinarith

/-- **Approximate reproduction, fixed game.** For a source rule `σ` under `μ` and a target
structure `ν` with the same prior, and `0 ≤ ε ≤ 1`,
`max 0 (r₀ - 2ε) ≤ r_ε ≤ (1 - ε) r₀`, where `r_ε` is the least regret over target rules
whose state–action law is within total variation `ε` of `ω_σ`. -/
theorem fixed_bounds (G : Game I Ω Act) (n : (i : I) → T → New i) (P : Information Ω S)
    (Q : Information Ω T) (hprior : P.prior = Q.prior) (σ : Ω → S → Law (Profile Act))
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    max 0 (Regret.fixedMinimum G n Q (Regret.outcome P σ) - 2 * ε) ≤
        approxMinimum G n Q (Regret.outcome P σ) ε ∧
      approxMinimum G n Q (Regret.outcome P σ) ε ≤
        (1 - ε) * Regret.fixedMinimum G n Q (Regret.outcome P σ) := by
  classical
  have hT : Nonempty T := by
    by_contra h
    have : IsEmpty T := not_nonempty_iff.mp h
    have := Q.total
    simp at this
  let C := independentCoupling P Q hprior (point (Classical.arbitrary T))
  let fa : Law (Profile Act) := point fun i ↦ Classical.arbitrary (Act i)
  have hrep : Regret.outcome Q (C.rule σ fa) = Regret.outcome P σ :=
    funext fun ω ↦ funext fun a ↦ C.rule_preserves_outcome σ fa ω a
  have hne : ∃ τ : Ω → T → Law (Profile Act),
      outcomeTV (Regret.outcome Q τ) (Regret.outcome P σ) ≤ ε :=
    ⟨_, by rw [hrep, outcomeTV_self]; exact h0⟩
  refine ⟨max_le (approxMinimum_nonneg G n Q _ hne) ?_,
    approxMinimum_le_mul G n Q _ ⟨_, hrep⟩ h0 h1⟩
  refine fixedMinimum_le_add G n Q _ (outcome_nonneg P σ) (fun θ ↦ ?_) hne
  rw [outcome_row_mass, hprior]

end Fixed

/-! ## Supremum over games -/

section Sup
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]

/-- The values `r_ε(G, σ)` over all finite games and all obedient source rules. -/
def approxMinima (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (ε : ℝ) :
    Set ℝ :=
  {r | ∃ (A : I → Type) (hF : (i : I) → Fintype (A i)) (hN : (i : I) → Nonempty (A i)),
    letI := hF
    letI := hN
    ∃ (G : Game I Ω A) (σ : Ω → Profile S → Law (Profile A)),
      G.Obedient (fun i s ↦ s i) P σ ∧
        approxMinimum G (fun i t ↦ t i) Q (Regret.outcome P σ) ε = r}

/-- `R_ε(μ, ν) = sup_G sup_{σ ∈ BCE(G, μ)} r_ε(G, σ)`. -/
def approxCost (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (ε : ℝ) : ℝ :=
  sSup (approxMinima P Q ε)

theorem fixedMinimum_le_cost (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : Game I Ω A) (σ : Ω → Profile S → Law (Profile A))
    (hσ : G.Obedient (fun i s ↦ s i) P σ) :
    Regret.fixedMinimum G (fun i t ↦ t i) Q (Regret.outcome P σ) ≤ cost P Q :=
  (Regret.R_isGreatest_minima P Q hprior).2 (Regret.minimum_mem G P Q _ _ σ hσ)

/-- **Approximate reproduction (Theorem 6.1).** For finite structures with a common prior and
`0 ≤ ε ≤ 1`, `max 0 (R - 2ε) ≤ R_ε ≤ (1 - ε) R`. -/
theorem approxCost_bounds (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    max 0 (cost P Q - 2 * ε) ≤ approxCost P Q ε ∧ approxCost P Q ε ≤ (1 - ε) * cost P Q := by
  have hub : ∀ r ∈ approxMinima P Q ε, r ≤ (1 - ε) * cost P Q := by
    rintro r ⟨A, hF, hN, hr⟩
    letI := hF
    letI := hN
    obtain ⟨G, σ, hσ, rfl⟩ := hr
    exact (fixed_bounds G (fun i (t : Profile T) ↦ t i) P Q hprior σ h0 h1).2.trans
      (mul_le_mul_of_nonneg_left (fixedMinimum_le_cost P Q hprior G σ hσ) (by linarith))
  obtain ⟨⟨A, hF, hN, hr⟩, -⟩ := Regret.R_isGreatest_minima P Q hprior
  letI := hF
  letI := hN
  obtain ⟨G, ν, ⟨σ, hσ, rfl⟩, hR⟩ := hr
  have hmem : approxMinimum G (fun i t ↦ t i) Q (Regret.outcome P σ) ε ∈ approxMinima P Q ε :=
    ⟨A, hF, hN, G, σ, hσ, rfl⟩
  have hlow := (fixed_bounds G (fun i (t : Profile T) ↦ t i) P Q hprior σ h0 h1).1
  have hR' : Regret.fixedMinimum G (fun i t ↦ t i) Q (Regret.outcome P σ) = cost P Q := hR
  rw [hR'] at hlow
  exact ⟨hlow.trans (le_csSup ⟨_, hub⟩ hmem), csSup_le ⟨_, hmem⟩ hub⟩

/-- Every fixed-game value is at most the approximate cost. -/
theorem le_approxCost (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : Game I Ω A) (σ : Ω → Profile S → Law (Profile A))
    (hσ : G.Obedient (fun i s ↦ s i) P σ) :
    approxMinimum G (fun i t ↦ t i) Q (Regret.outcome P σ) ε ≤ approxCost P Q ε := by
  have hub : ∀ r ∈ approxMinima P Q ε, r ≤ (1 - ε) * cost P Q := by
    rintro r ⟨A, hF, hN, hr⟩
    letI := hF
    letI := hN
    obtain ⟨G, σ, hσ, rfl⟩ := hr
    exact (fixed_bounds G (fun i (t : Profile T) ↦ t i) P Q hprior σ h0 h1).2.trans
      (mul_le_mul_of_nonneg_left (fixedMinimum_le_cost P Q hprior G σ hσ) (by linarith))
  exact le_csSup ⟨_, hub⟩ ⟨A, inferInstance, inferInstance, G, σ, hσ, rfl⟩

/-- At zero tolerance the approximate cost is the replication cost: `R₀ = R`. -/
theorem approxCost_zero (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) : approxCost P Q 0 = cost P Q := by
  have h := approxCost_bounds P Q hprior le_rfl zero_le_one
  simp only [mul_zero, sub_zero, one_mul] at h
  exact le_antisymm h.2 ((le_max_right _ _).trans h.1)

end Sup

end Approx
end PrivateForecast
end
