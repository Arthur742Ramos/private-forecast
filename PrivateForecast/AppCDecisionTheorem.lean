module

public import PrivateForecast.AppCDecisionDual

/-!
# The decision theorem: `R^dec = η^dec ≤ R`, with parts (a)–(d)

Assembles the decision theorem (`thm:decision`) from `PrivateForecast/AppCDecision.lean` and
`PrivateForecast/AppCDecisionDual.lean`.

* `labelled_fixedMinimum_ge` (the lower bound and part (c)): in the *labelled* environment,
  player `i` chooses a label `ℓᵢ ∈ Sᵢ` and a report `zᵢ ∈ Sᵢ × Tᵢ` and earns `vᵢ(θ, zᵢ)` for
  the tests `vᵢ` of `decision_certificate`; following the source rule earns `W_i(vᵢ)`. Every
  exact reproduction under the target has regret at least `η^dec`, because the law of the
  state, the recommended labels and the new signals is a coupling, and reporting
  `(ℓᵢ, tᵢ)` earns `E_{γ̄ᵢ} vᵢ`.
* `decCost_eq_etaDec`: `R^dec = η^dec`; `decision_theorem` adds `η^dec ≤ η = R`.
* `exists_attaining_environment` and `card_labelActions`: the supremum is attained by a
  decision environment in which player `i` has `|Sᵢ|² |Tᵢ|` actions (part (c)).
* `optimal_coupling_works` (part (b)): a coupling attaining `η^dec` reproduces every decision
  environment with regret at most `η^dec`.
* `etaDec_eq_zero_iff` and `decCost_eq_zero_iff` (part (d)): `η^dec = 0` if and only if some
  coupling makes every `tᵢ` conditionally independent of `θ` given `sᵢ`.
* Part (a) is `Decision.decError_isGreatest`.
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Decision
open QIS

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}

/-! ### Product of point masses -/

omit [Fintype Ω] [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
theorem productLaw_point {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (c a : (i : I) → A i) : productLaw (fun i ↦ point (c i)) a = if c = a then 1 else 0 := by
  show ∏ i, point (c i) (a i) = _
  by_cases h : c = a
  · subst h; simp [point]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact prod_eq_zero (mem_univ i) (by simp [point, hi])

/-! ### The labelled environment -/

/-- Actions of the labelled environment: a label `ℓᵢ ∈ Sᵢ` and a report `zᵢ ∈ Sᵢ × Tᵢ`. -/
abbrev LabelAct (S T : I → Type) (i : I) := S i × (S i × T i)

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
/-- Player `i` has `|Sᵢ|² |Tᵢ|` actions. -/
theorem card_labelActions (i : I) :
    Fintype.card (LabelAct S T i) = Fintype.card (S i) ^ 2 * Fintype.card (T i) := by
  simp only [LabelAct, Fintype.card_prod]; ring

/-- The labelled payoff: the label is payoff-irrelevant, the report is scored by `vᵢ`. -/
def labelPayoff (v : (i : I) → Ω × (S i × T i) → ℝ) (i : I) (θ : Ω) (a : LabelAct S T i) : ℝ :=
  v i (θ, a.2)

/-- The source behaviour: keep the old signal as label and report a best report. -/
def labelRule (zs : (i : I) → S i → S i × T i) (i : I) (x : S i) : Law (LabelAct S T i) :=
  point (x, zs i x)

/-- The recommended labels. -/
def labels (a : Profile (LabelAct S T)) : Profile S := fun i ↦ (a i).1

/-- The source action profile at the old profile `s`. -/
def labelProfile (zs : (i : I) → S i → S i × T i) (s : Profile S) : Profile (LabelAct S T) :=
  fun i ↦ (s i, zs i (s i))

omit [Fintype Ω] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
theorem decRule_label (zs : (i : I) → S i → S i × T i) (θ : Ω) (s : Profile S)
    (a : Profile (LabelAct S T)) :
    decRule (labelRule zs) θ s a = if labelProfile zs s = a then 1 else 0 :=
  productLaw_point _ a

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
/-- The state/action outcome of the source rule, integrated against a function of the
actions. -/
theorem outcome_label_sum (zs : (i : I) → S i → S i × T i) (θ : Ω)
    (F : Profile (LabelAct S T) → ℝ) :
    ∑ a, Regret.outcome P (decRule (labelRule zs)) θ a * F a =
      ∑ s, P.weight θ s * F (labelProfile zs s) := by
  simp only [Regret.outcome, decRule_label, sum_mul, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_ite_eq]; simp

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)] in
theorem payoff_eq_outcome {A : Type} [Fintype A] (τ : Ω → Profile T → Law A)
    (F : Ω → A → ℝ) :
    payoff Q τ (fun θ _ a ↦ F θ a) = ∑ θ, ∑ a, Regret.outcome Q τ θ a * F θ a := by
  unfold payoff Regret.outcome Rows.expected
  refine sum_congr rfl fun θ _ ↦ ?_
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun t _ ↦ sum_congr rfl fun a _ ↦ by ring

/-- The coupling of the source and the target defined by a target rule in the labelled
environment: the law of the state, the recommended labels and the new signals. -/
def labelCoupling (zs : (i : I) → S i → S i × T i)
    (τ : Ω → Profile T → Law (Profile (LabelAct S T)))
    (hτ : Regret.outcome Q τ = Regret.outcome P (decRule (labelRule zs))) : Coupling P Q where
  weight θ s t := Q.weight θ t * ∑ a, if labels a = s then τ θ t a else 0
  nonneg θ s t := mul_nonneg (Q.nonneg θ t) (sum_nonneg fun a _ ↦ by
    split_ifs <;> simp [(τ θ t).nonneg])
  left θ s := by
    have h1 : ∑ t, Q.weight θ t * ∑ a, (if labels a = s then τ θ t a else 0) =
        ∑ a, Regret.outcome Q τ θ a * (if labels a = s then 1 else 0) := by
      simp only [Regret.outcome, mul_sum, mul_ite, mul_one, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp
    rw [h1, hτ, outcome_label_sum]
    refine (sum_eq_single s (fun s' _ hs ↦ ?_) (by simp)).trans ?_
    · have : labels (labelProfile zs s') = s' := rfl
      simp [this, hs]
    · have : labels (labelProfile zs s) = s := rfl
      simp [this]
  right θ t := by
    rw [← mul_sum, sum_comm]
    have : ∑ a, ∑ s, (if labels a = s then τ θ t a else 0) = 1 := by
      simp only [sum_ite_eq, mem_univ, ite_true]
      have := (τ θ t).sum_one; unfold mass at this; exact this
    rw [this, mul_one]

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
theorem pairScore_labelCoupling (zs : (i : I) → S i → S i × T i)
    (τ : Ω → Profile T → Law (Profile (LabelAct S T)))
    (hτ : Regret.outcome Q τ = Regret.outcome P (decRule (labelRule zs))) (i : I)
    (f : Ω × (S i × T i) → ℝ) :
    pairScore (labelCoupling zs τ hτ) i f =
      ∑ θ, ∑ t, Q.weight θ t * ∑ a, τ θ t a * f (θ, ((a i).1, t i)) := by
  unfold pairScore
  refine sum_congr rfl fun θ _ ↦ ?_
  rw [← sum_coupling_mul, sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [labelCoupling, mul_assoc, ← mul_sum]
  congr 1
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_ite_eq]
  simp [labels]

variable [Nonempty I]

/-- **The lower bound of the decision theorem.** In the labelled environment built from the
certificate of `decision_certificate`, every exact reproduction of the source outcome under the
target has regret at least `η^dec`. -/
theorem labelled_maximum_ge (hprior : P.prior = Q.prior) (p : Law I)
    (v : (i : I) → Ω × (S i × T i) → ℝ) (hv : ∀ i y, v i y ∈ Set.Icc (0 : ℝ) 1)
    (hcert : ∀ C : Coupling P Q,
      etaDec P Q ≤ ∑ i, p i * (pairScore C i (v i) - sourceScore P i (v i)))
    (zs : (i : I) → S i → S i × T i)
    (hzs : ∀ i x z, rowScore P i (v i) x z ≤ rowScore P i (v i) x (zs i x))
    (τ : Ω → Profile T → Law (Profile (LabelAct S T)))
    (hτ : Regret.outcome Q τ = Regret.outcome P (decRule (labelRule zs))) :
    etaDec P Q ≤ Regret.maximum (decGame (labelPayoff v) fun i θ a ↦ hv i (θ, a.2))
      (fun i t ↦ t i) Q τ := by
  classical
  have _ := hprior
  set G := decGame (labelPayoff v) fun i θ a ↦ hv i (θ, a.2)
  let d (i : I) : T i → LabelAct S T i → LabelAct S T i := fun t a ↦ (a.1, (a.1, t))
  have hgain (i : I) : G.deviate (fun i t ↦ t i) Q τ i (d i) - G.follow Q τ i =
      pairScore (labelCoupling zs τ hτ) i (v i) - sourceScore P i (v i) := by
    congr 1
    · rw [pairScore_labelCoupling]
      unfold Game.deviate payoff Rows.expected
      simp [G, decGame, labelPayoff, d]
    · unfold Game.follow
      have : payoff Q τ (fun θ _ a ↦ G.utility i θ a) =
          payoff Q τ (fun θ _ a ↦ v i (θ, (a i).2)) := rfl
      rw [this, payoff_eq_outcome, hτ]
      simp only [outcome_label_sum, labelProfile]
      rw [sourceScore_eq P i (v i) (zs i) (hzs i)]
      simp only [rowScore]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun θ _ ↦ sum_weight_mul P i θ (fun x ↦ v i (θ, zs i x))
  refine (hcert (labelCoupling zs τ hτ)).trans ?_
  calc ∑ i, p i * (pairScore (labelCoupling zs τ hτ) i (v i) - sourceScore P i (v i))
        ≤ ∑ i, p i * Regret.maximum G (fun i t ↦ t i) Q τ :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((hgain i).symm.le.trans (Regret.gain_le_maximum G _ Q τ i (d i))) (p.nonneg i)
    _ = _ := by rw [← sum_mul]; have := p.sum_one; unfold mass at this; rw [this, one_mul]

variable (P Q)

/-- **Part (c): an attaining decision environment.** Some decision environment with action
sets `LabelAct S T i = Sᵢ × (Sᵢ × Tᵢ)` (of size `|Sᵢ|² |Tᵢ|`, `card_labelActions`) has least
regret exactly `η^dec`, and `R^dec = η^dec`. -/
theorem exists_attaining_environment (hprior : P.prior = Q.prior) :
    ∃ (u : (i : I) → Ω → LabelAct S T i → ℝ) (hu : ∀ i θ b, u i θ b ∈ Set.Icc (0 : ℝ) 1)
      (b : (i : I) → S i → Law (LabelAct S T i)), BestReply P u b ∧
      Regret.fixedMinimum (decGame u hu) (fun i t ↦ t i) Q (Regret.outcome P (decRule b)) =
        etaDec P Q ∧ decCost P Q = etaDec P Q := by
  classical
  obtain ⟨C₀, h₀, p, v, hv, hker, hcert⟩ := decision_certificate hprior
  choose zs hzs using fun i ↦ exists_best_report P i (v i)
  have hu : ∀ i θ (a : LabelAct S T i), labelPayoff v i θ a ∈ Set.Icc (0 : ℝ) 1 :=
    fun i θ a ↦ hv i (θ, a.2)
  have hb : BestReply P (labelPayoff v) (labelRule zs) := by
    intro i x a ha c
    have : a = (x, zs i x) := by
      by_contra hne
      exact ha (by simp [labelRule, point, Ne.symm hne])
    subst this
    exact hzs i x c.2
  have hlow : etaDec P Q ≤ Regret.fixedMinimum (decGame (labelPayoff v) hu) (fun i t ↦ t i) Q
      (Regret.outcome P (decRule (labelRule zs))) := by
    obtain ⟨hout, -⟩ := maximum_rule_le_decError (labelPayoff v) hu C₀ hb
      (point fun i ↦ Classical.arbitrary _)
    refine le_csInf ⟨_, _, hout, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact labelled_maximum_ge hprior p v hv hcert zs (fun i ↦ hzs i) τ hτ
  obtain ⟨h1, -, h3⟩ := decCost_eq_of_witness P Q hprior (labelPayoff v) hu (labelRule zs) hb C₀
    hlow fun i ↦ (decError_le C₀ i (h₀ i)).trans (hker i)
  exact ⟨labelPayoff v, hu, labelRule zs, hb, h3, h1⟩

/-- **`R^dec = η^dec`.** -/
theorem decCost_eq_etaDec (hprior : P.prior = Q.prior) : decCost P Q = etaDec P Q := by
  obtain ⟨_, _, _, _, _, h⟩ := exists_attaining_environment P Q hprior
  exact h

/-- **The decision theorem.** `R^dec(μ, ν) = η^dec(μ, ν) ≤ R(μ, ν)`, and `η^dec ≤ η`. -/
theorem decision_theorem (hprior : P.prior = Q.prior) :
    decCost P Q = etaDec P Q ∧ etaDec P Q ≤ cost P Q ∧ etaDec P Q ≤ eta P Q := by
  have h := decCost_eq_etaDec P Q hprior
  have hc := decCost_le_cost P Q hprior
  have he : cost P Q = eta P Q := QIS.operational_eq_statistical _ _ hprior
  exact ⟨h, h ▸ hc, he ▸ h ▸ hc⟩

/-- `η^dec` is attained: some coupling has `maxᵢ D_i(γ) = η^dec`. -/
theorem etaDec_attained (hprior : P.prior = Q.prior) :
    ∃ C : Coupling P Q, univ.sup' univ_nonempty (fun i ↦ decError C i) = etaDec P Q := by
  obtain ⟨C₀, h₀, -, -, -, hker, -⟩ := decision_certificate hprior
  exact ⟨C₀, le_antisymm (sup'_le _ _ fun i _ ↦ (decError_le C₀ i (h₀ i)).trans (hker i))
    (etaDec_le C₀)⟩

/-- **Part (b).** A coupling attaining `η^dec` works in every decision environment: the
transported rule `τ = Σₛ γ(s | θ, t) σ(· | θ, s)` reproduces the source outcome with regret at
most `η^dec`. -/
theorem optimal_coupling_works (hprior : P.prior = Q.prior) :
    ∃ C : Coupling P Q, univ.sup' univ_nonempty (fun i ↦ decError C i) = etaDec P Q ∧
      ∀ (A : I → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
        (u : (i : I) → Ω → A i → ℝ) (hu : ∀ i θ b, u i θ b ∈ Set.Icc (0 : ℝ) 1)
        (b : (i : I) → S i → Law (A i)), BestReply P u b → ∀ fa : Law ((i : I) → A i),
        Regret.outcome Q (C.rule (decRule b) fa) = Regret.outcome P (decRule b) ∧
          Regret.maximum (decGame u hu) (fun i t ↦ t i) Q (C.rule (decRule b) fa) ≤
            etaDec P Q := by
  obtain ⟨C, hC⟩ := etaDec_attained P Q hprior
  refine ⟨C, hC, fun A _ _ u hu b hb fa ↦ ?_⟩
  obtain ⟨h1, h2⟩ := maximum_rule_le_decError u hu C hb fa
  exact ⟨h1, hC ▸ h2⟩

/-! ### Part (d) -/

omit [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
theorem pairLaw_nonneg (C : Coupling P Q) (i : I) (θ : Ω) (z : S i × T i) :
    0 ≤ pairLaw C i θ z :=
  sum_nonneg fun s _ ↦ sum_nonneg fun t _ ↦ by split_ifs <;> simp [C.nonneg]

omit [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
theorem sum_pairLaw (C : Coupling P Q) (i : I) (θ : Ω) (x : S i) :
    ∑ y, pairLaw C i θ (x, y) = oldLaw P i θ x := by
  simp only [pairLaw, oldLaw]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm]
  by_cases hs : s i = x
  · simp only [hs, true_and]
    rw [← C.left θ s]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_ite_eq]; simp
  · simp [hs]

/-- **Part (d).** `η^dec(μ, ν) = 0` if and only if some coupling makes every new signal `tᵢ`
conditionally independent of `θ` given the old signal `sᵢ`, in the form
`γ̄ᵢ(θ, x, y) μ̄ᵢ(x) = μ̄ᵢ(θ, x) γ̄ᵢ(x, y)`. -/
theorem etaDec_eq_zero_iff (hprior : P.prior = Q.prior) :
    etaDec P Q = 0 ↔ ∃ C : Coupling P Q, ∀ i θ x y,
      pairLaw C i θ (x, y) * (∑ θ', oldLaw P i θ' x) =
        oldLaw P i θ x * ∑ θ', pairLaw C i θ' (x, y) := by
  constructor
  · intro h0
    obtain ⟨C₀, h₀, -, -, -, hker, -⟩ := decision_certificate hprior
    refine ⟨C₀, fun i ↦ ?_⟩
    have hz : kernelError C₀ i (h₀ i) = 0 :=
      le_antisymm (h0 ▸ hker i) (kernelError_nonneg C₀ i (h₀ i))
    have heq (θ : Ω) (z : S i × T i) : pairLaw C₀ i θ z = garbled P i (h₀ i) θ z := by
      unfold kernelError tv at hz
      have hsum : ∑ p : Ω × (S i × T i), |pairLaw C₀ i p.1 p.2 - garbled P i (h₀ i) p.1 p.2| = 0 :=
        by linarith
      have := (sum_eq_zero_iff_of_nonneg fun p _ ↦ abs_nonneg _).mp hsum (θ, z) (mem_univ _)
      exact sub_eq_zero.mp (abs_eq_zero.mp this)
    exact quadratic_condIndep (oldLaw P i) (pairLaw C₀ i) (oldLaw_nonneg P i)
      (pairLaw_nonneg P Q C₀ i) (sum_pairLaw P Q C₀ i) (h₀ i) heq
  · rintro ⟨C, hC⟩
    exact (decCost_eq_zero_of_condIndep P Q hprior C hC).2

/-- **Part (d), for the decision cost.** `R^dec(μ, ν) = 0` if and only if some coupling makes
every `tᵢ` conditionally independent of `θ` given `sᵢ`. -/
theorem decCost_eq_zero_iff (hprior : P.prior = Q.prior) :
    decCost P Q = 0 ↔ ∃ C : Coupling P Q, ∀ i θ x y,
      pairLaw C i θ (x, y) * (∑ θ', oldLaw P i θ' x) =
        oldLaw P i θ x * ∑ θ', pairLaw C i θ' (x, y) := by
  rw [decCost_eq_etaDec P Q hprior]
  exact etaDec_eq_zero_iff P Q hprior

end Decision
end PrivateForecast
end
