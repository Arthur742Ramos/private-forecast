module

public import Mathlib

/-!
# The incentive cost of correlated forecasts: advertised statements

This file is the statement surface of the formalization of *The Incentive Cost of Correlated
Forecasts: Reproducing Bayes Correlated Equilibrium Outcomes across Independent Markets*.
It imports only Mathlib.

## Part 1: replication cost (copied verbatim from the companion library)

The first part repeats, verbatim, the statement surface of the companion library
`quantitative-individual-sufficiency-lean` (commit `cd4a67a`). It defines finite information
structures, couplings, finite games with payoffs in `[0,1]`, obedience, exact reproduction of a
joint state–action law and the replication cost `QIS.Comparison.R`. All laws are finite. A
decision rule draws an entire recommended action profile. Each player sees only their own
signal and recommendation. The source and target share a state prior. A common coupling must
fit both state–signal marginals simultaneously. The benchmark uses exact equality of the joint
state–action law and ex ante payoff gains.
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
## The report grid of the Brier contract

Copied verbatim from the library (`PrivateForecast/Contracts.lean`).
-/

namespace PrivateForecast
namespace Brier

/-- The report grid `{1 - α, 1/2, α}`. -/
inductive Grid
  | low
  | mid
  | high
  deriving DecidableEq

instance : Fintype Grid :=
  Fintype.ofList [.low, .mid, .high] fun
    | .low => List.mem_cons_self
    | .mid => List.mem_cons_of_mem _ List.mem_cons_self
    | .high => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

instance : Nonempty Grid := ⟨.mid⟩

end Brier
end PrivateForecast

/-!
## Part 2: objects of the paper

Players observe their own coordinate of a signal profile `(i : I) → S i`. The source
structure `P` (the paper's `μ`) is replaced by the target structure `Q` (`ν`).
-/

namespace PrivateForecast.Palomar
open QIS Finset

section Objects
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

/-- The replication cost `R(μ, ν)` (Definition 2.2): the smallest ex-ante deviation gain that
must be tolerated, uniformly over finite games with payoffs in `[0,1]`, to reproduce every Bayes
correlated equilibrium outcome under `P` exactly under `Q`, when every player observes its own
coordinate of the signal profile. -/
abbrev cost (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i)) : ℝ :=
  Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i)

/-- A group `J` of players is compatible (Definition 3.1) if a single coupling of `P` and `Q`
and private kernels `g i` give every member of `J` simulation error zero: player `i`'s new
signal is, under the coupling, a private garbling of its old signal. -/
def Compatible (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i))
    (J : Finset I) : Prop :=
  ∃ C : Coupling P Q, ∃ g : (i : I) → S i → Law (T i),
    ∀ i ∈ J, Rows.distance (C.rows (fun s ↦ s i) (fun t ↦ t i)) (g i) = 0

end Objects

section Cover
variable {I : Type} [Fintype I] [DecidableEq I]

/-- A lottery over groups of players, supported on the family `𝒞`. -/
structure Lottery (𝒞 : Finset I → Prop) where
  weight : Finset I → ℝ
  nonneg : ∀ J, 0 ≤ weight J
  total : ∑ J, weight J = 1
  support : ∀ J, ¬ 𝒞 J → weight J = 0

/-- The probability `λ{J : i ∈ J}` that player `i` belongs to the drawn group. -/
def Lottery.cover {𝒞 : Finset I → Prop} (lot : Lottery 𝒞) (i : I) : ℝ :=
  ∑ J, if i ∈ J then lot.weight J else 0

/-- The covering value `β(𝒞) = max_{λ ∈ Δ(𝒞)} min_i λ{J ∈ 𝒞 : i ∈ J}`, written as the
supremum of the coverage levels that some lottery guarantees to every player. -/
def coverValue (𝒞 : Finset I → Prop) : ℝ :=
  sSup {b | ∃ lot : Lottery 𝒞, ∀ i, b ≤ lot.cover i}

end Cover

section Limit
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

/-- The independent-market limit `L(μ, ν) = 1 - β(𝒞(μ, ν))`. -/
def limitValue (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i)) : ℝ :=
  1 - coverValue (Compatible P Q)

/-- `Pn` is the law `μ^{⊗ n}` of `n` independent markets: states are independent across
markets, every player observes one signal per market, and market `k` is distributed as `P`. -/
def IsMarketPower (P : Information Ω ((i : I) → S i)) (n : ℕ)
    (Pn : Information (Fin n → Ω) ((i : I) → Fin n → S i)) : Prop :=
  ∀ θ s, Pn.weight θ s = ∏ k, P.weight (θ k) (fun i ↦ s i k)

end Limit

section Binary
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The joint law of the state and the signals of the group `J`, evaluated at `(ω, s|_J)`. -/
def groupMarginal (P : Information Bool (I → Bool)) (J : Finset I) (ω : Bool) (s : I → Bool) :
    ℝ :=
  ∑ t ∈ univ.filter (fun t : I → Bool ↦ ∀ i ∈ J, t i = s i), P.weight ω t

/-- A binary forecasting structure with accuracy `α` (Definition 4.1): the binary state is
uniform and every player's binary forecast equals the state with probability `α` in each
state. Each player's own forecasting experiment is then the same in all such structures.
Uniformity is stated as `P.prior true = P.prior false`; the two priors sum to one. -/
def IsBinaryForecast (P : Information Bool (I → Bool)) (α : ℝ) : Prop :=
  P.prior true = P.prior false ∧
    ∀ i θ, ∑ s, (if s i = θ then P.weight θ s else 0) = α * P.prior θ

end Binary

section Persistent
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]

/-- `Pn` is the persistent-state law `μ^{(n)}`: one state `θ` is drawn from the prior and every
player then receives `n` forecasts of it, conditionally independent across periods, each
period distributed as under `P` given `θ`. -/
def IsPersistentPower (P : Information Ω ((i : I) → S i)) (n : ℕ)
    (Pn : Information Ω ((i : I) → Fin n → S i)) : Prop :=
  ∀ θ s, Pn.weight θ s = P.prior θ * ∏ k, (P.weight θ (fun i ↦ s i k) / P.prior θ)

/-- Player `i`'s one-period forecasting experiment in state `θ`: the conditional law of its
signal given `θ` (the zero function when `θ` has prior probability zero). -/
def ownExperiment (P : Information Ω ((i : I) → S i)) (i : I) (θ : Ω) : S i → ℝ :=
  fun a ↦ (∑ s, if s i = a then P.weight θ s else 0) / P.prior θ

/-- The probability that the predictor `h` recovers player `i`'s target experiment
`ψᵢ(θ)` from its source experiment `ϕᵢ(θ)`. -/
def predictionAccuracy (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i))
    (i : I) (h : (S i → ℝ) → (T i → ℝ)) : ℝ := by
  classical
  exact ∑ θ, if h (ownExperiment P i θ) = ownExperiment Q i θ then P.prior θ else 0

/-- `ρᵢ`: the error of the best prediction of `ψᵢ(θ)` from `ϕᵢ(θ)` (Section 7). -/
def predictionError (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i))
    (i : I) : ℝ :=
  1 - sSup (Set.range (predictionAccuracy P Q i))

end Persistent

/-!
## Part 3: advertised results
-/

open Filter Topology

section Main
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

/-- The laws `μ^{⊗ n}` of independent markets exist for every `n`. -/
theorem marketPower_exists (P : Information Ω ((i : I) → S i)) (n : ℕ) :
    ∃ Pn : Information (Fin n → Ω) ((i : I) → Fin n → S i), IsMarketPower P n Pn := by
  sorry

/-- **Theorem 3.2 (independent-market limit).** There are `c, C > 0` such that, for all
`n ≥ 1`, `L - C e^{-cn} ≤ R_n ≤ L (1 - K^{-n})` with `K = max_i |T_i|`; in particular
`R_n → L`. Here `R_n` is the replication cost between the `n`-market laws. -/
theorem independentMarketLimit [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i))
    (hprior : P.prior = Q.prior) :
    ∃ c > 0, ∃ C > 0,
      ∀ (Pn : (n : ℕ) → Information (Fin n → Ω) ((i : I) → Fin n → S i))
        (Qn : (n : ℕ) → Information (Fin n → Ω) ((i : I) → Fin n → T i)),
        (∀ n, IsMarketPower P n (Pn n)) → (∀ n, IsMarketPower Q n (Qn n)) →
        (∀ n : ℕ, 0 < n →
          limitValue P Q - C * Real.exp (-c * n) ≤ cost (Pn n) (Qn n) ∧
          cost (Pn n) (Qn n) ≤
            limitValue P Q * (1 - 1 / ((univ.sup fun i ↦ Fintype.card (T i) : ℕ) : ℝ) ^ n)) ∧
        Tendsto (fun n ↦ cost (Pn n) (Qn n)) atTop (𝓝 (limitValue P Q)) := by
  sorry

/-- **Corollary 3.3 (two players).** With two players the limit is `0` if both are compatible
together, `1/2` if each is compatible alone but not both together, and `1` if some player is
not compatible alone. -/
theorem twoPlayerTrichotomy [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i))
    (hI : Fintype.card I = 2) (hprior : P.prior = Q.prior)
    (Pn : (n : ℕ) → Information (Fin n → Ω) ((i : I) → Fin n → S i))
    (Qn : (n : ℕ) → Information (Fin n → Ω) ((i : I) → Fin n → T i))
    (hPn : ∀ n, IsMarketPower P n (Pn n)) (hQn : ∀ n, IsMarketPower Q n (Qn n)) :
    (Compatible P Q univ ∧ Tendsto (fun n ↦ cost (Pn n) (Qn n)) atTop (𝓝 0)) ∨
      ((∀ i, Compatible P Q {i}) ∧ ¬ Compatible P Q univ ∧
        Tendsto (fun n ↦ cost (Pn n) (Qn n)) atTop (𝓝 (1 / 2))) ∨
      ((∃ i, ¬ Compatible P Q {i}) ∧ Tendsto (fun n ↦ cost (Pn n) (Qn n)) atTop (𝓝 1)) := by
  sorry

end Main

/-- **Example 3.5 and Appendix B (the leading example).** Two firms, a fair binary demand
state. Under `P` each firm receives its own forecast, correct with probability `3/4`,
independently across firms given the state; under `Q` both firms receive one common forecast
correct with probability `3/4`. Then each firm alone is compatible but the pair is not,
`R_1 = 3/28`, the reverse replacement costs `1/16`, `R_2 = 39/206`,
`R_3 = 501541/2126080`, the limit is `1/2`, and `R_n → 1/2`. -/
theorem leadingExample (P Q : Information Bool (Fin 2 → Bool))
    (hP : ∀ θ s, P.weight θ s =
      1 / 2 * ((if s 0 = θ then 3 / 4 else 1 / 4) * (if s 1 = θ then 3 / 4 else 1 / 4)))
    (hQ : ∀ θ t, Q.weight θ t =
      1 / 2 * (if t 0 = t 1 then (if t 0 = θ then 3 / 4 else 1 / 4) else 0))
    (Pn : (n : ℕ) → Information (Fin n → Bool) (Fin 2 → Fin n → Bool))
    (Qn : (n : ℕ) → Information (Fin n → Bool) (Fin 2 → Fin n → Bool))
    (hPn : ∀ n, IsMarketPower P n (Pn n)) (hQn : ∀ n, IsMarketPower Q n (Qn n)) :
    (∀ i, Compatible P Q {i}) ∧ ¬ Compatible P Q univ ∧
      cost P Q = 3 / 28 ∧ cost Q P = 1 / 16 ∧
      cost (Pn 2) (Qn 2) = 39 / 206 ∧ cost (Pn 3) (Qn 3) = 501541 / 2126080 ∧
      limitValue P Q = 1 / 2 ∧
      Tendsto (fun n ↦ cost (Pn n) (Qn n)) atTop (𝓝 (1 / 2)) := by
  sorry

/-- **Theorem 4.3 (realization).** Let `𝒟` be any downward-closed family of groups of `m`
players and `α ∈ (1/2, 1)`. For every `δ > 0` there are full-support structures with a uniform
binary state and binary signals, at total-variation distance at most `δ`, whose compatibility
family is exactly `𝒟`, such that every group in `𝒟` has the same joint law of the state and its
signals under both. The source is a binary forecasting structure with accuracy `α`, and so is
the target when `𝒟` contains every singleton. -/
theorem realization (m : ℕ) (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1)
    (D : Finset (Fin m) → Prop) (h0 : D ∅) (hdown : ∀ A B, A ⊆ B → D B → D A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P Q : Information Bool (Fin m → Bool),
      (∀ θ s, 0 < P.weight θ s) ∧ (∀ θ t, 0 < Q.weight θ t) ∧
      tv (fun x : Bool × (Fin m → Bool) ↦ P.weight x.1 x.2) (fun x ↦ Q.weight x.1 x.2) ≤ δ ∧
      (∀ J, D J → ∀ θ s, groupMarginal P J θ s = groupMarginal Q J θ s) ∧
      Compatible P Q = D ∧ IsBinaryForecast P α ∧
      ((∀ i, D {i}) → IsBinaryForecast Q α) := by
  sorry

/-- **Corollary 4.4 (possible limits).** For every accuracy `α ∈ (1/2, 1)`, every rational
`r ∈ [0, 1)` and every `δ > 0`, there are full-support binary forecasting structures with
accuracy `α`, so that every player's own forecasting experiment is unchanged, at
total-variation distance at most `δ`, whose independent-market limit is `r`. -/
theorem limitSpectrum (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1) (r : ℚ) (h0 : 0 ≤ r)
    (h1 : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ P Q : Information Bool (Fin m → Bool),
      IsBinaryForecast P α ∧ IsBinaryForecast Q α ∧
      (∀ θ s, 0 < P.weight θ s) ∧ (∀ θ t, 0 < Q.weight θ t) ∧
      tv (fun x : Bool × (Fin m → Bool) ↦ P.weight x.1 x.2) (fun x ↦ Q.weight x.1 x.2) ≤ δ ∧
      limitValue P Q = r ∧
      ∀ (Pn : (n : ℕ) → Information (Fin n → Bool) (Fin m → Fin n → Bool))
        (Qn : (n : ℕ) → Information (Fin n → Bool) (Fin m → Fin n → Bool)),
        (∀ n, IsMarketPower P n (Pn n)) → (∀ n, IsMarketPower Q n (Qn n)) →
        Tendsto (fun n ↦ cost (Pn n) (Qn n)) atTop (𝓝 (r : ℝ)) := by
  sorry

/-- **Corollary 4.4 (audits).** For `1 ≤ k ≤ m` players and every `δ > 0` there are
full-support binary forecasting structures at total-variation distance at most `δ` in which
every group of at most `k` of the `m` players has exactly the same joint law of the state and
its forecasts, yet `R_n ≤ 1 - k/m` for every `n` and `R_n → 1 - k/m`. -/
theorem auditSharpness {m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hk : k ≤ m) (α : ℝ)
    (hα : 1 / 2 < α) (hα1 : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P Q : Information Bool (Fin m → Bool),
      IsBinaryForecast P α ∧ IsBinaryForecast Q α ∧
      (∀ θ s, 0 < P.weight θ s) ∧ (∀ θ t, 0 < Q.weight θ t) ∧
      tv (fun x : Bool × (Fin m → Bool) ↦ P.weight x.1 x.2) (fun x ↦ Q.weight x.1 x.2) ≤ δ ∧
      (∀ J : Finset (Fin m), J.card ≤ k → ∀ θ s, groupMarginal P J θ s = groupMarginal Q J θ s) ∧
      limitValue P Q = 1 - k / m ∧
      ∀ (Pn : (n : ℕ) → Information (Fin n → Bool) (Fin m → Fin n → Bool))
        (Qn : (n : ℕ) → Information (Fin n → Bool) (Fin m → Fin n → Bool)),
        (∀ n, IsMarketPower P n (Pn n)) → (∀ n, IsMarketPower Q n (Qn n)) →
        (∀ n, cost (Pn n) (Qn n) ≤ 1 - k / m) ∧
        Tendsto (fun n ↦ cost (Pn n) (Qn n)) atTop (𝓝 (1 - k / m : ℝ)) := by
  sorry

/-- **Proposition 5.2, existence.** For `α ∈ [0, 1]` the universal Brier contract is a family of
finite games with payoffs in `[0, 1]`. In the `n`-market game each player reports a vector
`q ∈ {1 - α, 1/2, α}ⁿ` and is paid
`U_n(q, θ) = (1/n)(1 - ℓ(q, θ)) + (1 - 1/n) 1{ℓ(q, θ) ≤ α(1 - α) - ζ_n}`, where
`ℓ(q, θ) = (1/n) ∑ₖ (qᵏ - θᵏ)²` is the average Brier loss and
`ζ_n = √(log(n²/κ)/(2n))` with `κ = (2α - 1)²/4`. A player's payment depends only on its own
report and the realized states. -/
theorem brierContract_exists {I : Type} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (val : Brier.Grid → ℝ) (hval : val .low = 1 - α ∧ val .mid = 1 / 2 ∧ val .high = α) :
    ∃ G : (n : ℕ) → Game I (Fin n → Bool) (fun _ ↦ Fin n → Brier.Grid),
      ∀ n i θ a, (G n).utility i θ a =
        (1 / n) * (1 - (1 / n) * ∑ k, (val (a i k) - if θ k then 1 else 0) ^ 2) +
          (1 - 1 / n) * (if (1 / n) * ∑ k, (val (a i k) - if θ k then 1 else 0) ^ 2 ≤
            α * (1 - α) - Real.sqrt (Real.log ((n : ℝ) ^ 2 / ((2 * α - 1) ^ 2 / 4)) / (2 * n))
            then 1 else 0) := by
  sorry

/-- **Proposition 5.2 (a universal Brier contract).** Let `P` and `Q` be binary forecasting
structures with accuracy `α ∈ (1/2, 1)` and let `G` be the universal Brier contract.
(i) Truthful reporting is strictly optimal: in every market block, a player who observed the
forecast vector `s` strictly prefers reporting its posterior vector (`α` where `sᵏ` is true,
`1 - α` where it is false) to any other report. In particular the truthful rule `σ` is obedient
under the `n`-market source law. (ii) Exact reproduction of the truthful outcome under the
`n`-market target law eventually forces a deviation gain of at least `L - ε` for some player,
where `L` is the independent-market limit. -/
theorem brierContract {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1)
    (val : Brier.Grid → ℝ) (hval : val .low = 1 - α ∧ val .mid = 1 / 2 ∧ val .high = α)
    (G : (n : ℕ) → Game I (Fin n → Bool) (fun _ ↦ Fin n → Brier.Grid))
    (hG : ∀ n i θ a, (G n).utility i θ a =
      (1 / n) * (1 - (1 / n) * ∑ k, (val (a i k) - if θ k then 1 else 0) ^ 2) +
        (1 - 1 / n) * (if (1 / n) * ∑ k, (val (a i k) - if θ k then 1 else 0) ^ 2 ≤
          α * (1 - α) - Real.sqrt (Real.log ((n : ℝ) ^ 2 / ((2 * α - 1) ^ 2 / 4)) / (2 * n))
          then 1 else 0))
    (P Q : Information Bool (I → Bool)) (hP : IsBinaryForecast P α)
    (hQ : IsBinaryForecast Q α)
    (Pn : (n : ℕ) → Information (Fin n → Bool) (I → Fin n → Bool))
    (Qn : (n : ℕ) → Information (Fin n → Bool) (I → Fin n → Bool))
    (hPn : ∀ n, IsMarketPower P n (Pn n)) (hQn : ∀ n, IsMarketPower Q n (Qn n))
    (σ : (n : ℕ) → (Fin n → Bool) → (I → Fin n → Bool) → Law (I → Fin n → Brier.Grid))
    (hσ : ∀ n θ s, σ n θ s (fun j k ↦ if s j k then .high else .low) = 1) :
    (∀ n, 0 < n → ∀ i (s : Fin n → Bool) (a : I → Fin n → Brier.Grid),
      a i ≠ (fun k ↦ if s k then .high else .low) →
      ∑ θ, (∏ k, if θ k = s k then α else 1 - α) * (G n).utility i θ a <
        ∑ θ, (∏ k, if θ k = s k then α else 1 - α) *
          (G n).utility i θ (Function.update a i (fun k ↦ if s k then .high else .low))) ∧
    (∀ n, 0 < n → (G n).Obedient (fun i s ↦ s i) (Pn n) (σ n)) ∧
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ τ, Comparison.sameOutcome (Pn n) (Qn n) (σ n) τ →
      ∃ (i : I) (d : (Fin n → Bool) → (Fin n → Brier.Grid) → Fin n → Brier.Grid),
        limitValue P Q - ε ≤
          (G n).deviate (fun j t ↦ t j) (Qn n) τ i d - (G n).follow (Qn n) τ i := by
  sorry


/-- **Proposition 6.4 (additive games).** Let `σ` be a Bayes correlated equilibrium of a
one-market game `G` under `P`, where `P` and `Q` share a state prior, and let `n ≥ 1`. In the
additive block game `Gn`, whose payoff is the average of the one-market payoffs, the product
rule `σn` (independent copies of `σ` across markets) is a Bayes correlated equilibrium under the
`n`-market source law, and its outcome can be reproduced under the `n`-market target law with
all deviation gains at most `e` exactly when the one-market outcome can be reproduced under `Q`
with all deviation gains at most `e`. Additive games therefore do not amplify the cost. -/
theorem additiveGames {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
    {S T Act : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, Fintype (Act i)]
    [∀ i, Nonempty (Act i)] [∀ i, Nonempty (T i)]
    (G : Game I Ω Act) (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i))
    (hprior : P.prior = Q.prior) (σ : Ω → ((i : I) → S i) → Law ((i : I) → Act i))
    (hσ : G.Obedient (fun i s ↦ s i) P σ) {n : ℕ} (hn : 0 < n)
    (Pn : Information (Fin n → Ω) ((i : I) → Fin n → S i))
    (Qn : Information (Fin n → Ω) ((i : I) → Fin n → T i))
    (hPn : IsMarketPower P n Pn) (hQn : IsMarketPower Q n Qn)
    (Gn : Game I (Fin n → Ω) (fun i ↦ Fin n → Act i))
    (hGn : ∀ i θ a, Gn.utility i θ a = (∑ k, G.utility i (θ k) (fun j ↦ a j k)) / n)
    (σn : (Fin n → Ω) → ((i : I) → Fin n → S i) → Law ((i : I) → Fin n → Act i))
    (hσn : ∀ θ s a, σn θ s a = ∏ k, σ (θ k) (fun j ↦ s j k) (fun j ↦ a j k)) :
    Gn.Obedient (fun i s ↦ s i) Pn σn ∧
      ∀ e : ℝ,
        (∃ τ, Comparison.sameOutcome P Q σ τ ∧ ∀ i (d : T i → Act i → Act i),
            G.deviate (fun j t ↦ t j) Q τ i d - G.follow Q τ i ≤ e) ↔
        (∃ τn, Comparison.sameOutcome Pn Qn σn τn ∧
          ∀ i (d : (Fin n → T i) → (Fin n → Act i) → Fin n → Act i),
            Gn.deviate (fun j t ↦ t j) Qn τn i d - Gn.follow Qn τn i ≤ e) := by
  sorry


/-- **Theorem 7.1 (persistent state).** If the forecasts in different periods concern one
persistent state rather than independent states, the replication cost converges exponentially
fast to `maxᵢ ρᵢ`, the largest error of predicting a player's new one-period experiment from
its old one. The limit does not depend on how forecasts are correlated across players. -/
theorem persistentState {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
    {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
    [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i))
    (hprior : P.prior = Q.prior) :
    ∃ c > 0, ∃ C > 0,
      ∀ (Pn : (n : ℕ) → Information Ω ((i : I) → Fin n → S i))
        (Qn : (n : ℕ) → Information Ω ((i : I) → Fin n → T i)),
        (∀ n, IsPersistentPower P n (Pn n)) → (∀ n, IsPersistentPower Q n (Qn n)) →
        (∀ n : ℕ, 1 ≤ n →
          |cost (Pn n) (Qn n) - univ.sup' univ_nonempty (predictionError P Q)| ≤
            C * Real.exp (-c * n)) ∧
        Tendsto (fun n ↦ cost (Pn n) (Qn n)) atTop
          (𝓝 (univ.sup' univ_nonempty (predictionError P Q))) := by
  sorry

/-- **Section 7, leading example.** With one persistent state, the leading example's cost
converges to `0`, whereas with independent markets it converges to `1/2`. -/
theorem leadingExamplePersistent (P Q : Information Bool (Fin 2 → Bool))
    (hP : ∀ θ s, P.weight θ s =
      1 / 2 * ((if s 0 = θ then 3 / 4 else 1 / 4) * (if s 1 = θ then 3 / 4 else 1 / 4)))
    (hQ : ∀ θ t, Q.weight θ t =
      1 / 2 * (if t 0 = t 1 then (if t 0 = θ then 3 / 4 else 1 / 4) else 0))
    (Pn : (n : ℕ) → Information Bool (Fin 2 → Fin n → Bool))
    (Qn : (n : ℕ) → Information Bool (Fin 2 → Fin n → Bool))
    (hPn : ∀ n, IsPersistentPower P n (Pn n)) (hQn : ∀ n, IsPersistentPower Q n (Qn n)) :
    Tendsto (fun n ↦ cost (Pn n) (Qn n)) atTop (𝓝 0) := by
  sorry

end PrivateForecast.Palomar

/-!
## Part 4: private decision problems (candidate version 2)

The statements below are proposed for a second version. Parts 1–3 above are unchanged.

A *decision environment* for the source `P` is a game without payoff externalities, in which
player `i`'s payoff `u i θ (a i)` depends only on the state and its own action, together with a
source rule `σ(a | θ, s) = ∏ᵢ bᵢ(aᵢ | sᵢ)` in which every `bᵢ(· | sᵢ)` is supported on best
replies to the posterior given `sᵢ`. The decision analogue of the joint simulation error lets
each player turn its old signal into a pair `(sᵢ, tᵢ)` with a private kernel and compares the
result with the law of `(θ, sᵢ, tᵢ)` under a coupling.
-/

namespace PrivateForecast.Palomar
open QIS Finset

section DecisionObjects
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]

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

end PrivateForecast.Palomar
