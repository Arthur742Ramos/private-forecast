module

public import Mathlib

/-!
# The incentive cost of correlated information in decision environments: statements

This file is the statement surface of a Palomar entry that is separate from, and does not
replace, the registered entry `PALOMAR-2026-12-03-000098`. It imports only Mathlib and states
exactly three results, in namespace `PrivateForecast.PalomarDecision`:

* `decisionEnvironments`: over *decision environments* (finite games in which each player's
  payoff depends only on the state and its own action, with a source rule built from private
  best replies), the smallest deviation gain needed to reproduce the source outcome exactly
  under the target equals a quantity `η^dec` defined without games; the upper bound holds in
  every decision environment and one explicit environment attains it. Moreover `η^dec ≤ R`.
* `decisionZero`: `η^dec = 0` exactly when some coupling makes every player's new signal
  conditionally independent of the state given its old signal.
* `agreementExample`: an explicit pair of structures with `η^dec = 0` and `R = 3/40`, so
  decision environments can miss a change that general games detect.

## Part 1: replication cost

Part 1 is identical, byte for byte, to Part 1 of `PrivateForecastPalomar/Challenge.lean`, which
in turn repeats the statement surface of the companion library
`quantitative-individual-sufficiency-lean` (commit `cd4a67a`). It defines finite information
structures, couplings, finite games with payoffs in `[0,1]`, obedience, exact reproduction of a
joint state–action law and the replication cost `QIS.Comparison.R`. A rule draws a whole
recommended action profile; each player sees only its own signal and recommendation; a coupling
must fit both state–signal marginals; deviation gains are ex ante.
-/

@[expose] public noncomputable section
open scoped BigOperators
namespace QIS
section
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Total mass of a finite weight function. -/
def mass (p : X → ℝ) : ℝ := ∑ x, p x

/-- A nonnegative finite probability mass function of total mass one. -/
structure Law (X : Type*) [Fintype X] where
  weight : X → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  sum_one : mass weight = 1

instance : CoeFun (Law X) (fun _ ↦ X → ℝ) := ⟨Law.weight⟩

/-- Half the finite L¹ norm, also used on subprobabilities of unequal mass. -/
def tv (p q : X → ℝ) : ℝ := (∑ x, |p x - q x|) / 2
end

namespace Rows
variable {S T X : Type*} [Fintype S] [Fintype T] [Fintype X]

/-- Unnormalized joint rows grouped by original own signal, new own signal and hidden data. -/
def old (m : S → T → X → ℝ) (s : S) (x : X) : ℝ := ∑ t, m s t x

/-- Full joint TV distance to the old law followed by a private stochastic kernel. -/
def distance (m : S → T → X → ℝ) (g : S → Law T) : ℝ :=
  ∑ s, ∑ t, tv (m s t) (fun x ↦ g s t * old m s x)

variable {A : Type*} [Fintype A]
/-- Expected value of a function under a finite probability law. -/
def expected (p : Law A) (f : A → ℝ) : ℝ := ∑ a, p a * f a
end Rows

section
variable {Ω S T A O N : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype A]
  [Fintype O] [Fintype N]

/-- Joint probability law of the payoff state and an entire signal profile. -/
structure Information (Ω S : Type*) [Fintype Ω] [Fintype S] where
  weight : Ω → S → ℝ
  nonneg : ∀ ω s, 0 ≤ weight ω s
  total : (∑ ω, ∑ s, weight ω s) = 1

/-- State marginal obtained by summing over signal profiles. -/
def Information.prior (P : Information Ω S) (ω : Ω) : ℝ := mass (P.weight ω)

/-- A joint state/source/target law with the two prescribed marginals. -/
structure Coupling (P : Information Ω S) (Q : Information Ω T) where
  weight : Ω → S → T → ℝ
  nonneg : ∀ ω s t, 0 ≤ weight ω s t
  left : ∀ ω s, (∑ t, weight ω s t) = P.weight ω s
  right : ∀ ω t, (∑ s, weight ω s t) = Q.weight ω t

namespace Coupling
variable {P : Information Ω S} {Q : Information Ω T} (C : Coupling P Q)

/-- Group the same coupling by one player's original and new observations. Hidden data
includes the state and full original profile; on a fixed own-signal fiber this is equivalent
to retaining the state and only opponents' signals. -/
def rows (observe : S → O) (newObserve : T → N) (r : O) (z : N) (x : Ω × S) : ℝ := by
  classical
  exact if observe x.2 = r then ∑ t, if newObserve t = z then C.weight x.1 x.2 t else 0 else 0

end Coupling
end

section
variable {Ω S T O N A : Type*} [Fintype Ω] [Fintype S] [Fintype T] [Fintype O] [Fintype N]
  [Fintype A] {P : Information Ω S} {Q : Information Ω T}

/-- Ex ante payoff, integrated over the state, signal profile and joint recommendations. -/
def payoff (P : Information Ω S) (σ : Ω → S → Law A) (v : Ω → S → A → ℝ) : ℝ :=
  ∑ ω, ∑ s, P.weight ω s * Rows.expected (σ ω s) (v ω s)

/-- Finite game, with every player's payoff in the unit interval. -/
structure Game (I Ω : Type*) (A : I → Type*) where
  utility : I → Ω → ((j : I) → A j) → ℝ
  bounded : ∀ i ω a, utility i ω a ∈ Set.Icc (0:ℝ) 1

namespace Game
variable {I : Type*} [Fintype I] [DecidableEq I] {Act : I → Type*} [∀ i, Fintype (Act i)]
  {Old New : I → Type*} [∀ i, Fintype (Old i)] [∀ i, Fintype (New i)]
  (G : Game I Ω Act)
  (o : (i : I) → S → Old i) (n : (i : I) → T → New i)

/-- Expected utility under faithful obedience. -/
def follow (P : Information Ω S) (σ : Ω → S → Law (∀ i, Act i)) (i : I) : ℝ :=
  payoff P σ (fun ω _ a ↦ G.utility i ω a)

/-- Utility after changing only one's own action using own signal and recommendation. -/
def deviate (P : Information Ω S) (σ : Ω → S → Law (∀ i, Act i)) (i : I)
    (d : Old i → Act i → Act i) : ℝ :=
  payoff P σ (fun ω s a ↦ G.utility i ω (Function.update a i (d (o i s) (a i))))

/-- Weighted source obedience at every original private signal against every response to
the private recommendation. Identities outside that own-signal cell are implicit. -/
def Obedient (P : Information Ω S) (σ : Ω → S → Law (∀ i, Act i)) : Prop := by
  classical
  exact ∀ i (r : Old i) (e : Act i → Act i),
    (∑ x : Ω × S, (if o i x.2 = r then P.weight x.1 x.2 else 0) *
        Rows.expected (σ x.1 x.2) (fun a ↦ G.utility i x.1 (Function.update a i (e (a i))))) ≤
      ∑ x : Ω × S, (if o i x.2 = r then P.weight x.1 x.2 else 0) *
        Rows.expected (σ x.1 x.2) (G.utility i x.1)
end Game
end

namespace Comparison
variable {I Ω S T : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  [Fintype S] [Fintype T] {Old New : I → Type}
  [∀ i, Fintype (Old i)] [∀ i, Fintype (New i)]
  (P : Information Ω S) (Q : Information Ω T)
  (o : (i : I) → S → Old i) (n : (i : I) → T → New i)

/-- Exact equality of the joint state and recommended action distribution. -/
def sameOutcome {A : Type} [Fintype A] (σ : Ω → S → Law A) (τ : Ω → T → Law A) : Prop :=
  ∀ ω a, (∑ t, Q.weight ω t * τ ω t a) = ∑ s, P.weight ω s * σ ω s a

/-- The set of common accuracy levels for all finite games and all obedient source rules. -/
def operational : Set ℝ := {e | 0 ≤ e ∧
  ∀ (Act : I → Type) [∀ i, Fintype (Act i)] [∀ i, Nonempty (Act i)] (G : Game I Ω Act)
    (σ : Ω → S → Law (∀ i, Act i)), G.Obedient o P σ →
    ∃ τ : Ω → T → Law (∀ i, Act i), sameOutcome P Q σ τ ∧
      ∀ i (d : New i → Act i → Act i), G.deviate n Q τ i d - G.follow Q τ i ≤ e}

/-- The free-kernel bound uses one coupling, and one separately chosen private kernel
for each player. -/
def free : Set ℝ := {e | 0 ≤ e ∧ ∃ C : Coupling P Q, ∃ g : (i : I) → Old i → Law (New i),
  ∀ i, Rows.distance (C.rows (o i) (n i)) (g i) ≤ e}

/-- Infimum of universal exact-outcome regret tolerances. -/
def R : ℝ := sInf (operational P Q o n)
/-- Minimum maximum player error for a coupling and freely chosen private kernels. -/
def eta : ℝ := sInf (free P Q o n)
end Comparison
end QIS

/-!
## Part 2: decision environments

Players observe their own coordinate of a signal profile `(i : I) → S i`. The source
structure `P` (written `μ` in prose) is replaced by the target structure `Q` (`ν`).

A *decision environment* for the source `P` is a game without payoff externalities, in which
player `i`'s payoff `u i θ (a i)` depends only on the state and its own action, together with a
source rule `σ(a | θ, s) = ∏ᵢ bᵢ(aᵢ | sᵢ)` in which every `bᵢ(· | sᵢ)` is supported on best
replies to the posterior given `sᵢ`. The decision analogue of the joint simulation error lets
each player turn its old signal into a pair `(sᵢ, tᵢ)` with a private kernel and compares the
result with the law of `(θ, sᵢ, tᵢ)` under a coupling.
-/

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

section DecisionResults
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]

/-- **Decision environments.** With a common prior:
(1) in every decision environment the source rule is obedient and can be reproduced exactly
under `Q` with every ex-ante deviation gain at most `η^dec`;
(2) some decision environment, in which player `i` has the `|Sᵢ|² |Tᵢ|` actions
`Sᵢ × (Sᵢ × Tᵢ)`, forces a deviation gain of at least `η^dec` on every exact reproduction;
(3) `η^dec ≤ R`.
Together, (1) and (2) say that the replication cost over decision environments equals
`η^dec`. -/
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
  sorry

/-- **Zero decision cost.** With a common prior, `η^dec = 0` exactly when some coupling makes
every player's new signal conditionally independent of the state given its old signal (stated
in cross-multiplied form). -/
theorem decisionZero (P : Information Ω ((i : I) → S i))
    (Q : Information Ω ((i : I) → T i)) (hprior : P.prior = Q.prior) :
    etaDec P Q = 0 ↔ ∃ C : Coupling P Q, ∀ i θ x y,
      pairLaw C i θ (x, y) * (∑ θ', oldLaw P i θ' x) =
        oldLaw P i θ x * ∑ θ', pairLaw C i θ' (x, y) := by
  sorry

end DecisionResults

/-- **A signal about the rival's signals.** The state is a fair bit. Under `P`, player `0` sees
one forecast and player `1` sees two; the three forecasts are conditionally independent and
each is correct with probability `3/4`. Under `Q`, player `0` also learns whether player `1`'s
two forecasts agree. Every signal is a pair of booleans: player `0`'s source signal `x` is
stored as `(x, x)` and its target signal as `(x, c)`. Decision environments do not detect the
change (`η^dec = 0`), while the replication cost is `R = 3/40`. -/
theorem agreementExample (P Q : Information Bool (Fin 2 → Bool × Bool))
    (hP : ∀ θ s, P.weight θ s =
      1 / 2 * ((if (s 0).2 = (s 0).1 then (if (s 0).1 = θ then 3 / 4 else 1 / 4) else 0) *
        ((if (s 1).1 = θ then 3 / 4 else 1 / 4) * (if (s 1).2 = θ then 3 / 4 else 1 / 4))))
    (hQ : ∀ θ t, Q.weight θ t =
      1 / 2 * ((if (t 0).1 = θ then 3 / 4 else 1 / 4) *
        ((if (t 0).2 = decide ((t 1).1 = (t 1).2) then 1 else 0) *
          ((if (t 1).1 = θ then 3 / 4 else 1 / 4) * (if (t 1).2 = θ then 3 / 4 else 1 / 4))))) :
    etaDec P Q = 0 ∧ cost P Q = 3 / 40 := by
  sorry

end PrivateForecast.PalomarDecision
