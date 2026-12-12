module

public import PrivateForecast

/-!
# The incentive cost of correlated information in decision environments: proofs

The definitions of `PrivateForecastPalomarDecision/Challenge.lean`, Part 2, are repeated below;
`etaDec`, `pairLaw` and `oldLaw` are identified with the library's `PrivateForecast.Decision`
definitions by `rfl`. The three statements are derived from library results
(`PrivateForecast/AppCDecision*.lean` and `PrivateForecast/AppCAgreement*.lean`). Part 1 of the
Challenge comes from the companion library `QIS`, imported through `PrivateForecast`.

The bridge lemmas and proofs are those first written for a version-2 candidate of the
registered entry (commit `8bf17bf3c099c75050349a34fc9d0b477c3e754f`, not an ancestor of this
file), moved to their own namespace together with the `cost` abbreviation and the bridge
`sameOutcome_iff` from the same file.
-/

@[expose] public noncomputable section
open scoped BigOperators

namespace PrivateForecast.PalomarDecision
open QIS Finset

section DecisionObjects
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

/-- The replication cost `R(μ, ν)` over all finite games with payoffs in `[0,1]` (the cost
studied by the registered entry): the smallest ex-ante deviation gain that must be tolerated to
reproduce every Bayes correlated equilibrium outcome under `P` exactly under `Q`, when every
player observes its own coordinate of the signal profile. -/
abbrev cost (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i)) : ℝ :=
  Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i)

variable [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]

/-- The law `μ̄ᵢ` of the state and player `i`'s old signal. -/
def oldLaw (P : Information Ω ((i : I) → S i)) (i : I) (θ : Ω) (x : S i) : ℝ :=
  ∑ s, if s i = x then P.weight θ s else 0

/-- The law `γ̄ᵢ` of the state and player `i`'s old and new signals under a coupling. -/
def pairLaw {P : Information Ω ((i : I) → S i)} {Q : Information Ω ((i : I) → T i)}
    (C : Coupling P Q) (i : I) (θ : Ω) (z : S i × T i) : ℝ :=
  ∑ s, ∑ t, if s i = z.1 ∧ t i = z.2 then C.weight θ s t else 0

/-- The law `μ̄ᵢ hᵢ` obtained from `μ̄ᵢ` by a kernel `hᵢ : Sᵢ → Δ(Sᵢ × Tᵢ)`. -/
def garbled (P : Information Ω ((i : I) → S i)) (i : I) (h : S i → Law (S i × T i)) (θ : Ω)
    (z : S i × T i) : ℝ :=
  ∑ x, oldLaw P i θ x * h x z

/-- `Dᵢ(γ) = inf_h TV(γ̄ᵢ, μ̄ᵢ hᵢ)`. -/
def decError {P : Information Ω ((i : I) → S i)} {Q : Information Ω ((i : I) → T i)}
    (C : Coupling P Q) (i : I) : ℝ :=
  ⨅ h : S i → Law (S i × T i),
    tv (fun p : Ω × (S i × T i) ↦ pairLaw C i p.1 p.2) (fun p ↦ garbled P i h p.1 p.2)

/-- `η^dec(μ, ν) = inf_γ maxᵢ Dᵢ(γ)`. -/
def etaDec [Nonempty I] (P : Information Ω ((i : I) → S i))
    (Q : Information Ω ((i : I) → T i)) : ℝ :=
  ⨅ C : Coupling P Q, univ.sup' univ_nonempty fun i ↦ decError C i

/-- Every action in the support of `bᵢ(· | x)` maximizes player `i`'s expected payoff given
`sᵢ = x`. -/
def BestReply {A : I → Type} [∀ i, Fintype (A i)] (P : Information Ω ((i : I) → S i))
    (u : (i : I) → Ω → A i → ℝ) (b : (i : I) → S i → Law (A i)) : Prop :=
  ∀ i x a, b i x a ≠ 0 → ∀ c, ∑ θ, oldLaw P i θ x * u i θ c ≤ ∑ θ, oldLaw P i θ x * u i θ a

end DecisionObjects

theorem sameOutcome_iff {Ω S T A : Type} [Fintype Ω] [Fintype S] [Fintype T] [Fintype A]
    (P : Information Ω S) (Q : Information Ω T) (σ : Ω → S → Law A) (τ : Ω → T → Law A) :
    Comparison.sameOutcome P Q σ τ ↔ Regret.outcome Q τ = Regret.outcome P σ :=
  ⟨fun h ↦ funext fun ω ↦ funext fun a ↦ h ω a, fun h ω a ↦ congrFun (congrFun h ω) a⟩

section DecisionBridge
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]

theorem etaDec_eq [Nonempty I] (P : Information Ω ((i : I) → S i))
    (Q : Information Ω ((i : I) → T i)) : etaDec P Q = Decision.etaDec P Q := rfl

theorem pairLaw_eq {P : Information Ω ((i : I) → S i)} {Q : Information Ω ((i : I) → T i)}
    (C : Coupling P Q) (i : I) (θ : Ω) (z : S i × T i) :
    pairLaw C i θ z = Decision.pairLaw C i θ z := rfl

theorem oldLaw_eq (P : Information Ω ((i : I) → S i)) (i : I) (θ : Ω) (x : S i) :
    oldLaw P i θ x = Decision.oldLaw P i θ x := rfl

omit [Fintype I] [Fintype Ω] in
/-- A game whose payoffs depend only on the state and the player's own action is the decision
game of the library. -/
theorem eq_decGame {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : Game I Ω A)
    (u : (i : I) → Ω → A i → ℝ) (hG : ∀ i θ a, G.utility i θ a = u i θ (a i)) :
    ∃ hu : ∀ i θ c, u i θ c ∈ Set.Icc (0 : ℝ) 1, G = Decision.decGame u hu := by
  have hu : ∀ i θ c, u i θ c ∈ Set.Icc (0 : ℝ) 1 := by
    intro i θ c
    have h := G.bounded i θ (Function.update (fun j ↦ Classical.arbitrary (A j)) i c)
    rwa [hG, Function.update_self] at h
  refine ⟨hu, ?_⟩
  have he : G.utility = (Decision.decGame u hu).utility :=
    funext fun i ↦ funext fun θ ↦ funext fun a ↦ hG i θ a
  cases G
  cases he
  rfl

omit [Fintype Ω] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] in
/-- A rule given by independent private behaviour is the library's `decRule`. -/
theorem eq_decRule {A : I → Type} [∀ i, Fintype (A i)] (b : (i : I) → S i → Law (A i))
    (σ : Ω → ((i : I) → S i) → Law ((i : I) → A i))
    (hσ : ∀ θ s a, σ θ s a = ∏ i, b i (s i) (a i)) : σ = Decision.decRule b := by
  funext θ s
  have he : (σ θ s).weight = (Decision.decRule b θ s).weight := funext fun a ↦ hσ θ s a
  generalize σ θ s = l at he
  cases l
  cases he
  rfl

end DecisionBridge

section DecisionResults
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]

theorem decisionEnvironments (P : Information Ω ((i : I) → S i))
    (Q : Information Ω ((i : I) → T i)) (hprior : P.prior = Q.prior) :
    (∀ (A : I → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (G : Game I Ω A)
        (u : (i : I) → Ω → A i → ℝ), (∀ i θ a, G.utility i θ a = u i θ (a i)) →
        ∀ b : (i : I) → S i → Law (A i), BestReply P u b →
        ∀ σ : Ω → ((i : I) → S i) → Law ((i : I) → A i),
          (∀ θ s a, σ θ s a = ∏ i, b i (s i) (a i)) →
          G.Obedient (fun i s ↦ s i) P σ ∧
            ∃ τ, Comparison.sameOutcome P Q σ τ ∧ ∀ i (d : T i → A i → A i),
              G.deviate (fun j t ↦ t j) Q τ i d - G.follow Q τ i ≤ etaDec P Q) ∧
    (∃ (u : (i : I) → Ω → S i × (S i × T i) → ℝ)
        (b : (i : I) → S i → Law (S i × (S i × T i))),
        (∀ i θ c, u i θ c ∈ Set.Icc (0 : ℝ) 1) ∧ BestReply P u b ∧
        ∀ G : Game I Ω (fun i ↦ S i × (S i × T i)), (∀ i θ a, G.utility i θ a = u i θ (a i)) →
        ∀ σ : Ω → ((i : I) → S i) → Law ((i : I) → S i × (S i × T i)),
          (∀ θ s a, σ θ s a = ∏ i, b i (s i) (a i)) →
          ∀ τ, Comparison.sameOutcome P Q σ τ →
            ∃ i, ∃ d : T i → S i × (S i × T i) → S i × (S i × T i),
              etaDec P Q ≤ G.deviate (fun j t ↦ t j) Q τ i d - G.follow Q τ i) ∧
    etaDec P Q ≤ cost P Q := by
  classical
  refine ⟨?_, ?_, (Decision.decision_theorem P Q hprior).2.1⟩
  · intro A _ _ G u hG b hb σ hσ
    obtain ⟨hu, rfl⟩ := eq_decGame G u hG
    obtain rfl := eq_decRule b σ hσ
    refine ⟨Decision.decRule_obedient u hu hb, ?_⟩
    obtain ⟨C, hC⟩ := Decision.etaDec_attained P Q hprior
    let fa : Law ((i : I) → A i) := point fun i ↦ Classical.arbitrary (A i)
    obtain ⟨hout, hmax⟩ := Decision.maximum_rule_le_decError u hu C hb fa
    refine ⟨C.rule (Decision.decRule b) fa, (sameOutcome_iff _ _ _ _).2 hout, ?_⟩
    rw [← Regret.maximum_le_iff, etaDec_eq, ← hC]
    exact hmax
  · obtain ⟨u, hu, b, hb, hfix, -⟩ := Decision.exists_attaining_environment P Q hprior
    refine ⟨u, b, hu, hb, fun G hG σ hσ τ hτ ↦ ?_⟩
    obtain ⟨hu', rfl⟩ := eq_decGame G u hG
    obtain rfl := eq_decRule b σ hσ
    have hle : etaDec P Q ≤ Regret.maximum (Decision.decGame u hu') (fun i t ↦ t i) Q τ := by
      rw [etaDec_eq, ← hfix]
      apply csInf_le
      · exact ⟨0, by rintro _ ⟨τ, _, rfl⟩; exact Regret.maximum_nonneg _ _ _ τ⟩
      · exact ⟨τ, (sameOutcome_iff _ _ _ _).1 hτ, rfl⟩
    by_contra hcon
    have hlt : Regret.maximum (Decision.decGame u hu') (fun i t ↦ t i) Q τ < etaDec P Q := by
      unfold Regret.maximum
      rw [Finset.sup'_lt_iff]
      intro i _
      rw [Finset.sup'_lt_iff]
      intro d _
      exact lt_of_not_ge fun h ↦ hcon ⟨i, d, h⟩
    exact absurd hle (not_le.2 hlt)

theorem decisionZero (P : Information Ω ((i : I) → S i))
    (Q : Information Ω ((i : I) → T i)) (hprior : P.prior = Q.prior) :
    etaDec P Q = 0 ↔ ∃ C : Coupling P Q, ∀ i θ x y,
      pairLaw C i θ (x, y) * (∑ θ', oldLaw P i θ' x) =
        oldLaw P i θ x * ∑ θ', pairLaw C i θ' (x, y) :=
  Decision.etaDec_eq_zero_iff P Q hprior

end DecisionResults

theorem agreementExample (P Q : Information Bool (Fin 2 → Bool × Bool))
    (hP : ∀ θ s, P.weight θ s =
      1 / 2 * ((if (s 0).2 = (s 0).1 then (if (s 0).1 = θ then 3 / 4 else 1 / 4) else 0) *
        ((if (s 1).1 = θ then 3 / 4 else 1 / 4) * (if (s 1).2 = θ then 3 / 4 else 1 / 4))))
    (hQ : ∀ θ t, Q.weight θ t =
      1 / 2 * ((if (t 0).1 = θ then 3 / 4 else 1 / 4) *
        ((if (t 0).2 = decide ((t 1).1 = (t 1).2) then 1 else 0) *
          ((if (t 1).1 = θ then 3 / 4 else 1 / 4) * (if (t 1).2 = θ then 3 / 4 else 1 / 4))))) :
    etaDec P Q = 0 ∧ cost P Q = 3 / 40 := by
  have eP : P = Agreement.source := by
    have he : P.weight = Agreement.source.weight :=
      funext fun θ ↦ funext fun s ↦ (hP θ s).trans rfl
    cases P
    cases he
    rfl
  have eQ : Q = Agreement.target := by
    have he : Q.weight = Agreement.target.weight :=
      funext fun θ ↦ funext fun t ↦ (hQ θ t).trans rfl
    cases Q
    cases he
    rfl
  subst eP eQ
  exact ⟨Agreement.decCost_agreement.2, Agreement.cost_agreement⟩

end PrivateForecast.PalomarDecision
