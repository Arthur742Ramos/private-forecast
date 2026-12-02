module

public import PrivateForecast

/-!
# Proofs of the advertised statements

The definitions of `Challenge.lean`, Part 2, are repeated verbatim below. Each is identified
with the corresponding definition of the library `PrivateForecast`, and the advertised theorems
are derived from the library results. Part 1 of `Challenge.lean` comes from the companion
library `QIS`, imported through `PrivateForecast`.
-/

@[expose] public noncomputable section
open scoped BigOperators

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

end PrivateForecast.Palomar

namespace PrivateForecast.Palomar
open QIS Finset Filter Topology

section Bridge
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

theorem compatible_eq (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i)) :
    Compatible P Q = PrivateForecast.Compatible P Q := rfl

theorem coverValue_eq (𝒞 : Finset I → Prop) :
    coverValue 𝒞 = PrivateForecast.coverValue 𝒞 := by
  unfold coverValue PrivateForecast.coverValue PrivateForecast.coverLevels
  congr 1
  ext b
  constructor
  · rintro ⟨lot, h⟩
    exact ⟨⟨lot.weight, lot.nonneg, lot.total, lot.support⟩, h⟩
  · rintro ⟨lot, h⟩
    exact ⟨⟨lot.weight, lot.nonneg, lot.total, lot.support⟩, h⟩

theorem limitValue_eq (P : Information Ω ((i : I) → S i)) (Q : Information Ω ((i : I) → T i)) :
    limitValue P Q = PrivateForecast.limitValue P Q := by
  unfold limitValue PrivateForecast.limitValue
  rw [coverValue_eq, compatible_eq]

theorem eq_power {P : Information Ω ((i : I) → S i)} {n : ℕ}
    {Pn : Information (Fin n → Ω) ((i : I) → Fin n → S i)} (h : IsMarketPower P n Pn) :
    Pn = power P n := by
  have he : Pn.weight = (power P n).weight := funext fun θ ↦ funext fun s ↦ h θ s
  cases Pn
  cases he
  rfl

theorem isMarketPower_power (P : Information Ω ((i : I) → S i)) (n : ℕ) :
    IsMarketPower P n (power P n) := fun _ _ ↦ rfl

theorem cost_seq {P : Information Ω ((i : I) → S i)} {Q : Information Ω ((i : I) → T i)}
    {Pn : (n : ℕ) → Information (Fin n → Ω) ((i : I) → Fin n → S i)}
    {Qn : (n : ℕ) → Information (Fin n → Ω) ((i : I) → Fin n → T i)}
    (hPn : ∀ n, IsMarketPower P n (Pn n)) (hQn : ∀ n, IsMarketPower Q n (Qn n)) :
    (fun n ↦ cost (Pn n) (Qn n)) = marketCost P Q := by
  funext n
  rw [eq_power (hPn n), eq_power (hQn n)]

end Bridge

section BinaryBridge
variable {I : Type} [Fintype I] [DecidableEq I]

theorem groupMarginal_eq (P : Information Bool (I → Bool)) (J : Finset I) (ω : Bool)
    (s : I → Bool) : groupMarginal P J ω s = margAt P J ω s := rfl

theorem isBinaryForecast_of {P : Information Bool (I → Bool)} {α : ℝ}
    (h : BinaryForecast P α) : IsBinaryForecast P α :=
  ⟨(h.prior true).trans (h.prior false).symm, fun i θ ↦ h.accuracy i θ⟩

end BinaryBridge

section Main
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

theorem marketPower_exists (P : Information Ω ((i : I) → S i)) (n : ℕ) :
    ∃ Pn : Information (Fin n → Ω) ((i : I) → Fin n → S i), IsMarketPower P n Pn :=
  ⟨power P n, isMarketPower_power P n⟩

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
  classical
  obtain ⟨c, hc, C, hC, h⟩ := independent_market_bounds P Q hprior
  refine ⟨c, hc, C, hC, fun Pn Qn hPn hQn ↦ ?_⟩
  have hseq := cost_seq hPn hQn
  rw [limitValue_eq]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have e : cost (Pn n) (Qn n) = marketCost P Q n := congrFun hseq n
    rw [e]
    exact h n hn
  · rw [hseq]
    exact tendsto_marketCost P Q hprior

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
  classical
  rw [cost_seq hPn hQn, compatible_eq]
  exact two_player_trichotomy P Q hI hprior

end Main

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
  have eP : P = privateForecasts := by
    have he : P.weight = privateForecasts.weight := funext fun θ ↦ funext fun s ↦ hP θ s
    cases P
    cases he
    rfl
  have eQ : Q = commonForecast := by
    have he : Q.weight = commonForecast.weight := funext fun θ ↦ funext fun t ↦ hQ θ t
    cases Q
    cases he
    rfl
  subst eP eQ
  have hseq := cost_seq hPn hQn
  have e2 : cost (Pn 2) (Qn 2) = marketCost privateForecasts commonForecast 2 := congrFun hseq 2
  have e3 : cost (Pn 3) (Qn 3) = marketCost privateForecasts commonForecast 3 := congrFun hseq 3
  rw [e2, e3, hseq, limitValue_eq, compatible_eq]
  exact ⟨compatible_leading_singleton, not_compatible_leading_pair, cost_leading, cost_reverse,
    marketCost_leading_two, marketCost_leading_three, limitValue_leading,
    tendsto_marketCost_leading⟩

theorem realization (m : ℕ) (α : ℝ) (hα : 1 / 2 < α) (hα1 : α < 1)
    (D : Finset (Fin m) → Prop) (h0 : D ∅) (hdown : ∀ A B, A ⊆ B → D B → D A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P Q : Information Bool (Fin m → Bool),
      (∀ θ s, 0 < P.weight θ s) ∧ (∀ θ t, 0 < Q.weight θ t) ∧
      tv (fun x : Bool × (Fin m → Bool) ↦ P.weight x.1 x.2) (fun x ↦ Q.weight x.1 x.2) ≤ δ ∧
      (∀ J, D J → ∀ θ s, groupMarginal P J θ s = groupMarginal Q J θ s) ∧
      Compatible P Q = D ∧ IsBinaryForecast P α ∧
      ((∀ i, D {i}) → IsBinaryForecast Q α) := by
  classical
  obtain ⟨ε, hε0, hε, hεδ⟩ := Realization.exists_eps α hα1 D hδ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Realization.realization α hα hα1 D h0 ε hε0 hε hdown
  refine ⟨_, _, h1, h2, h3.trans hεδ, fun J hJ θ s ↦ h4 J hJ θ s, h5,
    isBinaryForecast_of (Realization.source_binaryForecast α hα hα1),
    fun hs ↦ isBinaryForecast_of (h6 hs)⟩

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
  obtain ⟨m, hm, P, Q, hP, hQ, hPp, hQp, htv, hL, hT⟩ :=
    Realization.limits_rat_binary α hα hα1 r h0 h1 hδ
  refine ⟨m, hm, P, Q, isBinaryForecast_of hP, isBinaryForecast_of hQ, hPp, hQp, htv,
    (limitValue_eq P Q).trans hL, fun Pn Qn hPn hQn ↦ ?_⟩
  rw [cost_seq hPn hQn]
  exact hT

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
  classical
  obtain ⟨ε, hε0, hε, hεδ⟩ :=
    Realization.exists_eps α hα1 (Realization.familyD (m := m) k) hδ
  obtain ⟨hPp, hQp, hmarg, -, hup, hL, hT⟩ := Realization.sharp_D hm hk α hα hα1 ε hε0 hε
  have htv := Realization.tv_source_target_le' α hα hα1 (Realization.familyD k)
    Realization.familyD_empty ε hε0 hε
  refine ⟨_, _, isBinaryForecast_of (Realization.source_binaryForecast α hα hα1),
    isBinaryForecast_of (Realization.target_binaryForecast α hα hα1 _ Realization.familyD_empty
      ε hε0 hε Realization.familyD_down fun i ↦ by simp [Realization.familyD, hk1]),
    hPp, hQp, htv.trans hεδ, fun J hJ θ s ↦ hmarg J hJ θ s, (limitValue_eq _ _).trans hL,
    fun Pn Qn hPn hQn ↦ ?_⟩
  have hseq := cost_seq hPn hQn
  refine ⟨fun n ↦ ?_, ?_⟩
  · have e : cost (Pn n) (Qn n) = marketCost _ _ n := congrFun hseq n
    rw [e]
    exact hup n
  · rw [hseq]
    exact hT


section BrierBridge
open Brier Sec5

theorem val_eq {α : ℝ} {val : Brier.Grid → ℝ}
    (hval : val .low = 1 - α ∧ val .mid = 1 / 2 ∧ val .high = α) : val = Grid.val α := by
  funext g
  cases g <;> simp [Grid.val, hval.1, hval.2.1, hval.2.2]

theorem formula_eq {I : Type} (α : ℝ) {val : Brier.Grid → ℝ}
    (hval : val .low = 1 - α ∧ val .mid = 1 / 2 ∧ val .high = α) (n : ℕ) (i : I)
    (θ : Fin n → Bool) (a : I → Fin n → Brier.Grid) :
    (1 / n) * (1 - (1 / n) * ∑ k, (val (a i k) - if θ k then 1 else 0) ^ 2) +
        (1 - 1 / n) * (if (1 / n) * ∑ k, (val (a i k) - if θ k then 1 else 0) ^ 2 ≤
          α * (1 - α) - Real.sqrt (Real.log ((n : ℝ) ^ 2 / ((2 * α - 1) ^ 2 / 4)) / (2 * n))
          then 1 else 0) = payment α (a i) θ := by
  rw [val_eq hval]
  rfl

theorem eq_brierGame {I : Type} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {val : Brier.Grid → ℝ}
    (hval : val .low = 1 - α ∧ val .mid = 1 / 2 ∧ val .high = α)
    {G : (n : ℕ) → Game I (Fin n → Bool) (fun _ ↦ Fin n → Brier.Grid)}
    (hG : ∀ n i θ a, (G n).utility i θ a =
      (1 / n) * (1 - (1 / n) * ∑ k, (val (a i k) - if θ k then 1 else 0) ^ 2) +
        (1 - 1 / n) * (if (1 / n) * ∑ k, (val (a i k) - if θ k then 1 else 0) ^ 2 ≤
          α * (1 - α) - Real.sqrt (Real.log ((n : ℝ) ^ 2 / ((2 * α - 1) ^ 2 / 4)) / (2 * n))
          then 1 else 0)) (n : ℕ) :
    G n = brierGame I h0 h1 n := by
  have he : (G n).utility = (brierGame I h0 h1 n).utility := by
    funext i θ a
    rw [hG, formula_eq α hval]
    rfl
  generalize G n = g at he
  cases g
  cases he
  rfl

theorem prior_half {I : Type} [Fintype I] [DecidableEq I] {P : Information Bool (I → Bool)}
    (h : P.prior true = P.prior false) (θ : Bool) : P.prior θ = 1 / 2 := by
  have htot : P.prior true + P.prior false = 1 := by
    have := P.total
    rw [Fintype.sum_bool] at this
    simpa [Information.prior, mass] using this
  cases θ <;> linarith

theorem binaryForecast_of {I : Type} [Fintype I] [DecidableEq I] {P : Information Bool (I → Bool)}
    {α : ℝ} (h : IsBinaryForecast P α) (h1 : 1 / 2 < α) (h2 : α < 1) : BinaryForecast P α where
  half_lt := h1
  lt_one := h2
  prior := prior_half h.1
  accuracy i θ := h.2 i θ

theorem eq_point {A : Type} [Fintype A] [DecidableEq A] (l : Law A) (x : A) (h : l x = 1) :
    l = point x := by
  have hz : ∀ y, y ≠ x → l y = 0 := by
    intro y hy
    have hs : ∑ z, l z = 1 := l.sum_one
    have hle : l x + l y ≤ ∑ z, l z := by
      rw [← Finset.sum_pair (Ne.symm hy)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun z _ _ ↦ l.nonneg z
    have := l.nonneg y
    linarith
  have he : l.weight = (point x).weight := by
    funext y
    rw [point_apply]
    by_cases hy : y = x
    · subst hy; simp [h]
    · rw [hz y hy, ite_eq_right_iff.mpr fun e ↦ absurd e.symm hy]
  cases l
  cases he
  rfl

theorem minimalBad_nonempty {I : Type} [Fintype I] [DecidableEq I]
    (P Q : Information Bool (I → Bool)) (E : Finset I) (hE : ¬ PrivateForecast.Compatible P Q E) :
    (minimalBad P Q).Nonempty := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases h : ∀ F, F ⊂ E → PrivateForecast.Compatible P Q F
    · exact ⟨E, (mem_minimalBad P Q).2 ⟨hE, h⟩⟩
    · push Not at h
      obtain ⟨F, hF, hFc⟩ := h
      exact ih F hF hFc

end BrierBridge

theorem brierContract_exists {I : Type} (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (val : Brier.Grid → ℝ) (hval : val .low = 1 - α ∧ val .mid = 1 / 2 ∧ val .high = α) :
    ∃ G : (n : ℕ) → Game I (Fin n → Bool) (fun _ ↦ Fin n → Brier.Grid),
      ∀ n i θ a, (G n).utility i θ a =
        (1 / n) * (1 - (1 / n) * ∑ k, (val (a i k) - if θ k then 1 else 0) ^ 2) +
          (1 - 1 / n) * (if (1 / n) * ∑ k, (val (a i k) - if θ k then 1 else 0) ^ 2 ≤
            α * (1 - α) - Real.sqrt (Real.log ((n : ℝ) ^ 2 / ((2 * α - 1) ^ 2 / 4)) / (2 * n))
            then 1 else 0) :=
  ⟨fun n ↦ Sec5.brierGame I h0 h1 n, fun n i θ a ↦ (formula_eq α hval n i θ a).symm⟩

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
  classical
  have h0 : 0 ≤ α := by linarith
  have h1 : α ≤ 1 := hα1.le
  have hGe : ∀ n, G n = Sec5.brierGame I h0 h1 n := eq_brierGame h0 h1 hval hG
  have hσe : ∀ n, σ n = Sec5.brierTruth (I := I) n := by
    intro n
    funext θ s
    exact eq_point _ _ (hσ n θ s)
  have hPe : ∀ n, Pn n = power P n := fun n ↦ eq_power (hPn n)
  have hQe : ∀ n, Qn n = power Q n := fun n ↦ eq_power (hQn n)
  have hPb := binaryForecast_of hP hα hα1
  have hQb := binaryForecast_of hQ hα hα1
  refine ⟨?_, ?_, ?_⟩
  · intro n hn i s a ha
    have hu : ∀ θ (b : I → Fin n → Brier.Grid), (G n).utility i θ b = Brier.payment α (b i) θ :=
      fun θ b ↦ by rw [hG, formula_eq α hval]
    simp only [hu, Function.update_self]
    have hm := Brier.truthful_strict_margin hα hα1 (n := n) hn s (a i) ha
    have hk : 0 < Brier.kappa α / (n : ℝ) ^ 3 := by
      have := Brier.kappa_pos hα
      positivity
    have e : ∀ q : Fin n → Brier.Grid, Brier.expectedPayment α s q =
        ∑ θ, (∏ k, if θ k = s k then α else 1 - α) * Brier.payment α q θ := fun q ↦ rfl
    rw [e, e] at hm
    exact lt_of_lt_of_le (by linarith) hm
  · intro n hn
    rw [hGe, hσe, hPe]
    exact Sec5.brier_obedient (Sec5.binaryForecast_isBinary hPb) hα hα1 hn
  · intro ε hε
    by_cases hH : (Sec5.minimalBad P Q).Nonempty
    · have ht := Sec5.tendsto_brierMinRegret_of_binaryForecast hPb hQb hH
      rw [← limitValue_eq] at ht
      obtain ⟨N, hN⟩ := (ht.eventually (eventually_gt_nhds (by linarith : limitValue P Q - ε <
        limitValue P Q))).exists_forall_of_atTop
      refine ⟨N, fun n hnN τ hτ ↦ ?_⟩
      have hb := (hN n hnN).le
      rw [hGe n]
      rw [hPe n, hQe n, hσe n] at hτ
      rw [hQe n]
      have hout : Regret.outcome (power Q n) τ =
          Regret.outcome (power P n) (Sec5.brierTruth (I := I) n) :=
        funext fun ω ↦ funext fun a ↦ hτ ω a
      obtain ⟨τ', -, hτ'eq, hτ'min⟩ := Regret.fixedMinimum_attained
        (Sec5.brierGame I h0 h1 n) (fun i t ↦ t i) (power Q n)
        (Regret.outcome (power P n) (Sec5.brierTruth (I := I) n)) ⟨τ, hout⟩
      have hle := hτ'min τ hout
      have hmax : limitValue P Q - ε ≤
          Regret.maximum (Sec5.brierGame I h0 h1 n) (fun i t ↦ t i) (power Q n) τ := by
        refine le_trans hb (le_trans (le_of_eq ?_) hle)
        rw [hτ'eq]
        rfl
      by_contra hcon
      push Not at hcon
      have hlt : Regret.maximum (Sec5.brierGame I h0 h1 n) (fun i t ↦ t i) (power Q n) τ <
          limitValue P Q - ε := by
        unfold Regret.maximum
        rw [Finset.sup'_lt_iff]
        intro i _
        rw [Finset.sup'_lt_iff]
        intro d _
        exact hcon i d
      linarith
    · have hc : PrivateForecast.Compatible P Q univ := by
        by_contra hc
        exact hH (minimalBad_nonempty P Q univ hc)
      have hL : limitValue P Q = 0 := by
        rw [limitValue_eq]
        unfold PrivateForecast.limitValue
        rw [coverValue_eq_one_of_univ hc]
        ring
      refine ⟨0, fun n _ τ _ ↦ ⟨Classical.arbitrary I, fun _ a ↦ a, ?_⟩⟩
      rw [hL]
      have : (G n).deviate (fun j t ↦ t j) (Qn n) τ (Classical.arbitrary I) (fun _ a ↦ a) =
          (G n).follow (Qn n) τ (Classical.arbitrary I) := by
        simp [Game.deviate, Game.follow, Function.update_eq_self]
      linarith

end PrivateForecast.Palomar
