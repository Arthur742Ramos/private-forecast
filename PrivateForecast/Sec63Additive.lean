module

public import PrivateForecast.Sec63Tools

/-!
# Section 6.3: Proposition 6.4 (additive games)

For a one-market game `G`, the `n`-market additive game `G^{(n)}` (`additive G n`) lets each
player choose one action per market and pays the average of the one-market payoffs.

* `additive_gain_le`: if every unilateral one-market deviation gains at most `r` against a
  one-market rule `τ`, then every *block* deviation (a function of the whole vector of own target
  signals and own recommendations) gains at most `r` against `τ^{⊗ n}` in `G^{(n)}`.
* `additive_obedient`: `σ^{⊗ n} ∈ BCE(G^{(n)}, μ^{⊗ n})` whenever `σ ∈ BCE(G, μ)`.
* `fixedMinimum_additive_le`: upper bound (product of an optimal reproduction).
* `le_fixedMinimum_additive`: lower bound (market projections and their uniform mixture).
* `additive_games`: Proposition 6.4.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Sec63
open QIS

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {Act : I → Type} [∀ i, Fintype (Act i)]

/-- The additive `n`-market game `G^{(n)}`: payoff is the average of one-market payoffs. -/
def additive (G : Game I Ω Act) (n : ℕ) : Game I (Fin n → Ω) (fun i ↦ Fin n → Act i) where
  utility i θ a := (∑ k, G.utility i (θ k) (market a k)) / n
  bounded i θ a := by
    refine ⟨div_nonneg (sum_nonneg fun k _ ↦ (G.bounded _ _ _).1) (Nat.cast_nonneg n), ?_⟩
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [div_le_one (by exact_mod_cast h)]
      calc ∑ k, G.utility i (θ k) (market a k) ≤ ∑ _k : Fin n, (1 : ℝ) :=
            sum_le_sum fun k _ ↦ (G.bounded _ _ _).2
        _ = n := by simp

theorem update_proj {n : ℕ} {X Y : Type} (y : Fin n → X) (k : Fin n) (c : X) (f : X → Y) :
    (fun j ↦ f (Function.update y k c j)) = Function.update (fun j ↦ f (y j)) k (f c) := by
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [Function.update_of_ne hj]

section Upper
variable {T : I → Type} [∀ i, Fintype (T i)]

/-- **Upper bound.** Block deviations against a product rule in an additive game gain at most
the largest one-market gain. Given a player's whole observation, the data of the other markets
are independent of market `k`, so in market `k` a block deviation is a mixture of one-market
deviations. -/
theorem additive_gain_le (G : Game I Ω Act) (Q : Information Ω (Profile T))
    (τ : Ω → Profile T → Law (Profile Act)) {r : ℝ}
    (hτ : ∀ i (δ : T i → Act i → Act i),
      G.deviate (fun i t ↦ t i) Q τ i δ - G.follow Q τ i ≤ r)
    (n : ℕ) (i : I) (d : (Fin n → T i) → (Fin n → Act i) → (Fin n → Act i)) :
    (additive G n).deviate (fun i t ↦ t i) (power Q n) (prodRule τ n) i d -
      (additive G n).follow (power Q n) (prodRule τ n) i ≤ r := by
  classical
  have hr0 : 0 ≤ r := by
    have := hτ i (fun _ a ↦ a)
    simpa [Game.deviate, Game.follow, Function.update_eq_self] using this
  let W := oneWeight Q τ
  let D : Fin n → (Fin n → Ω × Profile T × Profile Act) → ℝ := fun k x ↦
    G.utility i (x k).1
      (Function.update (x k).2.2 i (d (fun j ↦ (x j).2.1 i) (fun j ↦ (x j).2.2 i) k))
  let F : Fin n → (Fin n → Ω × Profile T × Profile Act) → ℝ := fun k x ↦
    G.utility i (x k).1 (x k).2.2
  have hdev : (additive G n).deviate (fun i t ↦ t i) (power Q n) (prodRule τ n) i d =
      ∑ x, (∏ k, W (x k)) * ((∑ k, D k x) / n) := by
    unfold Game.deviate; rw [payoff_prodRule]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [additive, market_update]
    rfl
  have hfol : (additive G n).follow (power Q n) (prodRule τ n) i =
      ∑ x, (∏ k, W (x k)) * ((∑ k, F k x) / n) := by
    unfold Game.follow; rw [payoff_prodRule]; rfl
  have hk : ∀ k, ∑ x, (∏ j, W (x j)) * (D k x - F k x) ≤ r := by
    intro k
    rw [resample (fun _ ↦ W) k W (sum_oneWeight Q τ)]
    have hupd : Function.update (fun _ : Fin n ↦ W) k W = fun _ ↦ W := by
      funext j; by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [hupd]
    calc ∑ y : Fin n → Ω × Profile T × Profile Act, (∏ j, W (y j)) *
            ∑ c, W c * (D k (Function.update y k c) - F k (Function.update y k c))
          ≤ ∑ y : Fin n → Ω × Profile T × Profile Act, (∏ j, W (y j)) * r := by
            refine sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_
              (prod_nonneg fun j _ ↦ oneWeight_nonneg Q τ _)
            have h := hτ i (fun t0 a0 ↦ d (Function.update (fun j ↦ (y j).2.1 i) k t0)
              (Function.update (fun j ↦ (y j).2.2 i) k a0) k)
            unfold Game.deviate Game.follow at h
            rw [payoff_sub, payoff_eq_sum] at h
            convert h using 2 with c
            simp only [D, F, Function.update_self]
            rw [update_proj y k c (fun x ↦ x.2.1 i), update_proj y k c (fun x ↦ x.2.2 i)]
      _ = r := by rw [← sum_mul, sum_prod_eq_one (fun _ ↦ W) (fun _ ↦ sum_oneWeight Q τ),
            one_mul]
  calc (additive G n).deviate (fun i t ↦ t i) (power Q n) (prodRule τ n) i d -
        (additive G n).follow (power Q n) (prodRule τ n) i
        = (∑ k, ∑ x, (∏ j, W (x j)) * (D k x - F k x)) / n := by
          rw [hdev, hfol, ← sum_sub_distrib]
          conv_rhs => rw [sum_comm, sum_div]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [← mul_sum, sum_sub_distrib]; ring
    _ ≤ (∑ _k : Fin n, r) / n :=
          div_le_div_of_nonneg_right (sum_le_sum fun k _ ↦ hk k) (Nat.cast_nonneg n)
    _ ≤ r := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h; simp [hr0]
          · rw [mul_div_cancel_left₀ _ (by exact_mod_cast h.ne')]

/-- `σ^{⊗ n} ∈ BCE(G^{(n)}, μ^{⊗ n})`: the upper-bound argument with `ν = μ` and `r = 0`. -/
theorem additive_obedient (G : Game I Ω Act) (P : Information Ω (Profile T))
    (σ : Ω → Profile T → Law (Profile Act)) (hσ : G.Obedient (fun i s ↦ s i) P σ) (n : ℕ) :
    (additive G n).Obedient (fun i s ↦ s i) (power P n) (prodRule σ n) := by
  apply obedient_of_deviate_le
  intro i d
  have h := additive_gain_le G P σ (r := 0) (fun i δ ↦ by
    have := deviate_le_follow G (fun i s ↦ s i) P σ hσ i δ; linarith) n i d
  linarith

end Upper

section Lower
variable {T : I → Type} [∀ i, Fintype (T i)] [∀ i, Nonempty (Act i)]
  (Q : Information Ω (Profile T)) {n : ℕ}
  (τ : (Fin n → Ω) → Profile (fun i ↦ Fin n → T i) → Law (Profile (fun i ↦ Fin n → Act i)))

theorem payoff_const {Sg Ac : Type} [Fintype Sg] [Fintype Ac] (P : Information Ω Sg)
    (ρ : Ω → Sg → Law Ac) (v : Ω → Sg → ℝ) :
    payoff P ρ (fun ω s _ ↦ v ω s) = ∑ ω, ∑ s, P.weight ω s * v ω s := by
  unfold payoff Rows.expected
  refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [← sum_mul, law_sum Ac (ρ ω s), one_mul]

/-- The joint weight of market `k`'s state, target signals and actions under `τ`. -/
def marketWeight (k : Fin n) (c : Ω × Profile T × Profile Act) : ℝ := by
  classical
  exact payoff (power Q n) τ (fun θ t a ↦ if (θ k, market t k, market a k) = c then 1 else 0)

theorem marketWeight_nonneg (k : Fin n) (c) : 0 ≤ marketWeight Q τ k c := by
  classical
  unfold marketWeight
  exact payoff_nonneg _ _ _ fun _ _ _ ↦ by split_ifs <;> norm_num

theorem marketWeight_spec (k : Fin n) (h : Ω × Profile T × Profile Act → ℝ) :
    payoff (power Q n) τ (fun θ t a ↦ h (θ k, market t k, market a k)) =
      ∑ c, marketWeight Q τ k c * h c := by
  classical
  have : (fun (θ : Fin n → Ω) (t : Profile (fun i ↦ Fin n → T i))
      (a : Profile (fun i ↦ Fin n → Act i)) ↦ h (θ k, market t k, market a k)) = fun θ t a ↦
      ∑ c, h c * (if (θ k, market t k, market a k) = c then (1 : ℝ) else 0) := by
    funext θ t a; simp
  rw [this, payoff_sum]
  exact sum_congr rfl fun c _ ↦ by rw [mul_comm]; rfl

theorem marketWeight_mass (k : Fin n) (ω : Ω) (t : Profile T) :
    ∑ a, marketWeight Q τ k (ω, t, a) = Q.weight ω t := by
  classical
  have h1 := marketWeight_spec Q τ k (fun c ↦ if c.1 = ω ∧ c.2.1 = t then (1 : ℝ) else 0)
  let τ0 : Ω → Profile T → Law (Profile Act) :=
    fun _ _ ↦ point (fun i ↦ Classical.arbitrary (Act i))
  have h2 := payoff_prodRule_market Q τ0 n k (fun c ↦ if c.1 = ω ∧ c.2.1 = t then (1 : ℝ) else 0)
  have e1 := payoff_const (power Q n) τ
    (fun θ s ↦ if θ k = ω ∧ market s k = t then (1 : ℝ) else 0)
  have e2 := payoff_const (power Q n) (prodRule τ0 n)
    (fun θ s ↦ if θ k = ω ∧ market s k = t then (1 : ℝ) else 0)
  have e3 := payoff_const Q τ0 (fun ω' s ↦ if ω' = ω ∧ s = t then (1 : ℝ) else 0)
  simp only at h1 h2 e1 e2 e3
  have hQ : ∑ ω', ∑ s, Q.weight ω' s * (if ω' = ω ∧ s = t then (1 : ℝ) else 0) =
      Q.weight ω t := by simp [ite_and]
  have hM : ∑ c, marketWeight Q τ k c * (if c.1 = ω ∧ c.2.1 = t then (1 : ℝ) else 0) =
      ∑ a, marketWeight Q τ k (ω, t, a) := by
    simp [Fintype.sum_prod_type, ite_and]
    rw [sum_comm]; simp
  rw [← hM, ← h1, e1, ← e2, h2, e3, hQ]

/-- The projection of `τ` on market `k`, normalized (arbitrarily on null cells). -/
def projRule (k : Fin n) (ω : Ω) (t : Profile T) : Law (Profile Act) :=
  conditional (fun a ↦ marketWeight Q τ k (ω, t, a)) (fun a ↦ marketWeight_nonneg Q τ k _)
    (point (fun i ↦ Classical.arbitrary (Act i)))

theorem weight_mul_projRule (k : Fin n) (ω : Ω) (t : Profile T) (a : Profile Act) :
    Q.weight ω t * projRule Q τ k ω t a = marketWeight Q τ k (ω, t, a) := by
  rw [← marketWeight_mass Q τ k ω t]
  exact mass_mul_conditional _ _ _ _

theorem payoff_projRule (k : Fin n) (h : Ω × Profile T × Profile Act → ℝ) :
    payoff (power Q n) τ (fun θ t a ↦ h (θ k, market t k, market a k)) =
      payoff Q (projRule Q τ k) (fun ω t a ↦ h (ω, t, a)) := by
  rw [marketWeight_spec, payoff_eq_sum]
  exact sum_congr rfl fun c _ ↦ by rw [oneWeight, weight_mul_projRule]

/-- The uniform mixture of the market projections. -/
def mixRule (hn : 0 < n) (ω : Ω) (t : Profile T) : Law (Profile Act) where
  weight a := (∑ k, projRule Q τ k ω t a) / n
  nonneg a := div_nonneg (sum_nonneg fun k _ ↦ (projRule Q τ k ω t).nonneg a) (Nat.cast_nonneg n)
  sum_one := by
    unfold mass
    rw [← sum_div, sum_comm]
    simp only [law_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self (by exact_mod_cast hn.ne')

theorem payoff_mixRule (hn : 0 < n) (v : Ω → Profile T → Profile Act → ℝ) :
    payoff Q (mixRule Q τ hn) v = (∑ k, payoff Q (projRule Q τ k) v) / n := by
  simp_rw [payoff_eq_sum]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [oneWeight, mixRule, mul_sum, sum_mul, sum_div]
  exact sum_congr rfl fun k _ ↦ by ring

/-- The block payoff of an averaged market function is its payoff under the mixture. -/
theorem payoff_average (hn : 0 < n) (h : Ω × Profile T × Profile Act → ℝ) :
    payoff (power Q n) τ (fun θ t a ↦ (∑ k, h (θ k, market t k, market a k)) / n) =
      payoff Q (mixRule Q τ hn) (fun ω t a ↦ h (ω, t, a)) := by
  have : (fun (θ : Fin n → Ω) (t : Profile (fun i ↦ Fin n → T i))
      (a : Profile (fun i ↦ Fin n → Act i)) ↦ (∑ k, h (θ k, market t k, market a k)) / (n : ℝ)) =
      fun θ t a ↦ ∑ k, (1 / (n : ℝ)) * h (θ k, market t k, market a k) := by
    funext θ t a; rw [sum_div]; exact sum_congr rfl fun k _ ↦ by ring
  rw [this, payoff_sum, payoff_mixRule, sum_div]
  exact sum_congr rfl fun k _ ↦ by rw [payoff_projRule]; ring

theorem outcome_eq_payoff {Sg Ac : Type} [Fintype Sg] [Fintype Ac] [DecidableEq Ω]
    [DecidableEq Ac] (P : Information Ω Sg) (ρ : Ω → Sg → Law Ac) (ω0 : Ω) (a0 : Ac) :
    Regret.outcome P ρ ω0 a0 = payoff P ρ (fun ω _ a ↦ if (ω, a) = (ω0, a0) then 1 else 0) := by
  rw [payoff_outcome]
  simp [Prod.mk.injEq, ite_and]

/-- Market projections of a reproduction of `ω_{σ^{⊗ n}}` reproduce `ω_σ`. -/
theorem outcome_projRule {S : I → Type} [∀ i, Fintype (S i)] (P : Information Ω (Profile S))
    (σ : Ω → Profile S → Law (Profile Act))
    (hτ : Regret.outcome (power Q n) τ = Regret.outcome (power P n) (prodRule σ n))
    (k : Fin n) : Regret.outcome Q (projRule Q τ k) = Regret.outcome P σ := by
  classical
  funext ω0 a0
  rw [outcome_eq_payoff, outcome_eq_payoff]
  have h1 := payoff_projRule Q τ k (fun c ↦ if (c.1, c.2.2) = (ω0, a0) then (1 : ℝ) else 0)
  have h2 := payoff_prodRule_market P σ n k
    (fun c ↦ if (c.1, c.2.2) = (ω0, a0) then (1 : ℝ) else 0)
  have h3 := payoff_eq_of_outcome (power P n) (power Q n) (prodRule σ n) τ hτ
    (fun θ a ↦ if (θ k, market a k) = (ω0, a0) then (1 : ℝ) else 0)
  simp only at h1 h2 h3
  rw [← h1, h3, h2]

theorem outcome_mixRule {S : I → Type} [∀ i, Fintype (S i)] (P : Information Ω (Profile S))
    (σ : Ω → Profile S → Law (Profile Act))
    (hτ : Regret.outcome (power Q n) τ = Regret.outcome (power P n) (prodRule σ n))
    (hn : 0 < n) : Regret.outcome Q (mixRule Q τ hn) = Regret.outcome P σ := by
  funext ω a
  have h : ∀ k, Regret.outcome Q (projRule Q τ k) ω a = Regret.outcome P σ ω a :=
    fun k ↦ by rw [outcome_projRule Q τ P σ hτ k]
  unfold Regret.outcome at h ⊢
  simp only [mixRule]
  have : ∀ t, Q.weight ω t * ((∑ k, projRule Q τ k ω t a) / n) =
      (∑ k, Q.weight ω t * projRule Q τ k ω t a) / n := fun t ↦ by rw [← mul_sum, mul_div_assoc]
  simp_rw [this]
  rw [← sum_div, sum_comm]
  simp_rw [h]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Applying a one-market deviation in every market: the block gain against `τ` equals the
one-market gain against the mixture of market projections. -/
theorem gain_blockwise (G : Game I Ω Act) (hn : 0 < n) (i : I) (δ : T i → Act i → Act i) :
    (additive G n).deviate (fun i t ↦ t i) (power Q n) τ i (fun tv av k ↦ δ (tv k) (av k)) -
      (additive G n).follow (power Q n) τ i =
    G.deviate (fun i t ↦ t i) Q (mixRule Q τ hn) i δ - G.follow Q (mixRule Q τ hn) i := by
  have hd := payoff_average Q τ hn
    (fun c ↦ G.utility i c.1 (Function.update c.2.2 i (δ (c.2.1 i) (c.2.2 i))))
  have hf := payoff_average Q τ hn (fun c ↦ G.utility i c.1 c.2.2)
  unfold Game.deviate Game.follow
  simp only [additive, market_update]
  simp only at hd hf
  rw [← hd, ← hf]

end Lower

section Min
variable {I' Ω' T' : Type} [Fintype I'] [DecidableEq I'] [Nonempty I'] [Fintype Ω'] [Fintype T']
  {New : I' → Type} [∀ i, Fintype (New i)] {A' : I' → Type} [∀ i, Fintype (A' i)]
  [∀ i, Nonempty (A' i)]

theorem fixedMinimum_le (G : Game I' Ω' A') (o : (i : I') → T' → New i) (Q : Information Ω' T')
    (ν : Ω' → ((i : I') → A' i) → ℝ) (τ : Ω' → T' → Law ((i : I') → A' i))
    (h : Regret.outcome Q τ = ν) : Regret.fixedMinimum G o Q ν ≤ Regret.maximum G o Q τ :=
  csInf_le ⟨0, by rintro _ ⟨τ', _, rfl⟩; exact Regret.maximum_nonneg G o Q τ'⟩ ⟨τ, h, rfl⟩

theorem le_fixedMinimum (G : Game I' Ω' A') (o : (i : I') → T' → New i) (Q : Information Ω' T')
    (ν : Ω' → ((i : I') → A' i) → ℝ) (hne : ∃ τ, Regret.outcome Q τ = ν) (b : ℝ)
    (h : ∀ τ, Regret.outcome Q τ = ν → b ≤ Regret.maximum G o Q τ) :
    b ≤ Regret.fixedMinimum G o Q ν := by
  obtain ⟨τ0, h0⟩ := hne
  exact le_csInf ⟨_, τ0, h0, rfl⟩ (by rintro _ ⟨τ, hτ, rfl⟩; exact h τ hτ)

end Min

section Main
variable [Nonempty I] [∀ i, Nonempty (Act i)] {S T : I → Type} [∀ i, Fintype (S i)]
  [∀ i, Fintype (T i)]

/-- **Upper bound of Proposition 6.4.** -/
theorem fixedMinimum_additive_le (G : Game I Ω Act) (P : Information Ω (Profile S))
    (Q : Information Ω (Profile T)) (σ : Ω → Profile S → Law (Profile Act))
    (hrep : ∃ τ, Regret.outcome Q τ = Regret.outcome P σ) (n : ℕ) :
    Regret.fixedMinimum (additive G n) (fun i t ↦ t i) (power Q n)
        (Regret.outcome (power P n) (prodRule σ n)) ≤
      Regret.fixedMinimum G (fun i t ↦ t i) Q (Regret.outcome P σ) := by
  obtain ⟨τ, hτ, hmin, -⟩ := Regret.fixedMinimum_attained G (fun i t ↦ t i) Q _ hrep
  rw [← hmin]
  refine (fixedMinimum_le _ _ _ _ (prodRule τ n) (outcome_prodRule_eq P Q σ τ hτ n)).trans ?_
  rw [Regret.maximum_le_iff]
  intro i d
  exact additive_gain_le G Q τ (fun i δ ↦ Regret.gain_le_maximum G _ Q τ i δ) n i d

/-- **Lower bound of Proposition 6.4.** Every reproduction of `ω_{σ^{⊗ n}}` has regret at least
the minimal one-market regret. -/
theorem le_fixedMinimum_additive (G : Game I Ω Act) (P : Information Ω (Profile S))
    (Q : Information Ω (Profile T)) (σ : Ω → Profile S → Law (Profile Act))
    (hrep : ∃ τ, Regret.outcome Q τ = Regret.outcome P σ) {n : ℕ} (hn : 0 < n) :
    Regret.fixedMinimum G (fun i t ↦ t i) Q (Regret.outcome P σ) ≤
      Regret.fixedMinimum (additive G n) (fun i t ↦ t i) (power Q n)
        (Regret.outcome (power P n) (prodRule σ n)) := by
  obtain ⟨τ1, hτ1⟩ := hrep
  refine le_fixedMinimum _ _ _ _ ⟨_, outcome_prodRule_eq P Q σ τ1 hτ1 n⟩ _ fun τ hτ ↦ ?_
  have hmix := outcome_mixRule Q τ P σ hτ hn
  refine (fixedMinimum_le _ _ _ _ (mixRule Q τ hn) hmix).trans ?_
  rw [Regret.maximum_le_iff]
  intro i δ
  rw [← gain_blockwise Q τ G hn i δ]
  exact Regret.gain_le_maximum _ _ _ τ i _

/-- **Proposition 6.4 (additive games).** If `σ ∈ BCE(G, μ)` and `ω_σ` can be reproduced
under `ν` (e.g. when `μ` and `ν` have the same state marginal), then for every `n ≥ 1`,
`σ^{⊗ n} ∈ BCE(G^{(n)}, μ^{⊗ n})` and the minimal regret of a reproduction of its outcome
under `ν^{⊗ n}` equals the minimal one-market regret `r`. -/
theorem additive_games (G : Game I Ω Act) (P : Information Ω (Profile S))
    (Q : Information Ω (Profile T)) (σ : Ω → Profile S → Law (Profile Act))
    (hσ : G.Obedient (fun i s ↦ s i) P σ)
    (hrep : ∃ τ, Regret.outcome Q τ = Regret.outcome P σ) {n : ℕ} (hn : 0 < n) :
    (additive G n).Obedient (fun i s ↦ s i) (power P n) (prodRule σ n) ∧
      Regret.fixedMinimum (additive G n) (fun i t ↦ t i) (power Q n)
          (Regret.outcome (power P n) (prodRule σ n)) =
        Regret.fixedMinimum G (fun i t ↦ t i) Q (Regret.outcome P σ) :=
  ⟨additive_obedient G P σ hσ n, le_antisymm (fixedMinimum_additive_le G P Q σ hrep n)
    (le_fixedMinimum_additive G P Q σ hrep hn)⟩

/-- With a common state marginal, an exact reproduction always exists. -/
theorem additive_games_of_prior [∀ i, Nonempty (T i)] (G : Game I Ω Act) (P : Information Ω (Profile S))
    (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior)
    (σ : Ω → Profile S → Law (Profile Act)) (hσ : G.Obedient (fun i s ↦ s i) P σ)
    {n : ℕ} (hn : 0 < n) :
    (additive G n).Obedient (fun i s ↦ s i) (power P n) (prodRule σ n) ∧
      Regret.fixedMinimum (additive G n) (fun i t ↦ t i) (power Q n)
          (Regret.outcome (power P n) (prodRule σ n)) =
        Regret.fixedMinimum G (fun i t ↦ t i) Q (Regret.outcome P σ) := by
  let fa : Law (Profile Act) := point (fun i ↦ Classical.arbitrary (Act i))
  let C := independentCoupling P Q hprior (point (fun i ↦ Classical.arbitrary (T i)))
  refine additive_games G P Q σ hσ ⟨C.rule σ fa, ?_⟩ hn
  funext ω a
  exact C.rule_preserves_outcome σ fa ω a

end Main

end Sec63
end PrivateForecast
