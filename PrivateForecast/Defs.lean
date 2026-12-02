module

public import QIS

/-!
# Basic objects of the paper

Definitions shared by the rest of the development.

* `cost P Q` is the replication cost `R(μ, ν)` of Definition 2.2, i.e. the operational
  quantity `QIS.Comparison.R` of the companion development, for players who observe their
  own coordinate of a signal profile.
* `simError` is the simulation error `e_i(γ, g_i)` of Definition 2.1 and `eta P Q` is
  `η(μ, ν)`.
* `Compatible P Q J` says that the group `J` is compatible (Definition 3.1).
* `coverValue 𝒞` is `β = max_{λ ∈ Δ(𝒞)} min_i λ{J ∈ 𝒞 : i ∈ J}` and `limitValue P Q` is
  `L(μ, ν) = 1 - β(𝒞(μ, ν))`.
* `power P n` is the law `μ^{⊗ n}` of `n` independent markets and `marketCost P Q n` is
  `R_n = R(μ^{⊗ n}, ν^{⊗ n})`.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

/-- A signal profile: one signal for every player. -/
abbrev Profile {I : Type} (S : I → Type) := (i : I) → S i

section Basic
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

/-- The replication cost `R(μ, ν)` (Definition 2.2). -/
abbrev cost (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) : ℝ :=
  Comparison.R P Q (fun i s ↦ s i) (fun i t ↦ t i)

/-- The statistical quantity `η(μ, ν)` (Definition 2.1). -/
abbrev eta (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) : ℝ :=
  Comparison.eta P Q (fun i s ↦ s i) (fun i t ↦ t i)

/-- The simulation error `e_i(γ, g_i) = TV(γ_i, μ ⊗ g_i)` of player `i`. -/
abbrev simError {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (i : I) (g : S i → Law (T i)) : ℝ :=
  Rows.distance (C.rows (fun s ↦ s i) (fun t ↦ t i)) g

/-- A group `J` is compatible if one coupling and private kernels give every member of `J`
simulation error zero (Definition 3.1). -/
def Compatible (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (J : Finset I) : Prop :=
  ∃ C : Coupling P Q, ∃ g : (i : I) → S i → Law (T i), ∀ i ∈ J, simError C i (g i) = 0

end Basic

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

/-- Coverage levels guaranteed to every player by some lottery on `𝒞`. -/
def coverLevels (𝒞 : Finset I → Prop) : Set ℝ :=
  {b | ∃ lot : Lottery 𝒞, ∀ i, b ≤ lot.cover i}

/-- The covering value `β(𝒞) = max_{λ ∈ Δ(𝒞)} min_i λ{J ∈ 𝒞 : i ∈ J}`. -/
noncomputable def coverValue (𝒞 : Finset I → Prop) : ℝ := sSup (coverLevels 𝒞)

end Cover

section Limit
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

/-- The independent-market limit `L(μ, ν) = 1 - β(𝒞(μ, ν))`. -/
noncomputable def limitValue (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) :
    ℝ :=
  1 - coverValue (Compatible P Q)

end Limit

section Power
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S : I → Type} [∀ i, Fintype (S i)]

/-- Rearrange a profile of signal vectors into a vector of market-level profiles. -/
def marketEquiv (S : I → Type) (n : ℕ) :
    Profile (fun i ↦ Fin n → S i) ≃ (Fin n → Profile S) where
  toFun s k i := s i k
  invFun s i k := s k i
  left_inv _ := rfl
  right_inv _ := rfl

/-- The signal profile of market `k`. -/
abbrev market {n : ℕ} (s : Profile (fun i ↦ Fin n → S i)) (k : Fin n) : Profile S :=
  fun i ↦ s i k

/-- Pair a state vector with a signal-profile vector market by market. -/
def pairEquiv (Ω X : Type) (n : ℕ) : (Fin n → Ω) × (Fin n → X) ≃ (Fin n → Ω × X) where
  toFun p k := (p.1 k, p.2 k)
  invFun x := (fun k ↦ (x k).1, fun k ↦ (x k).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_power_eq {n : ℕ} (f : Fin n → Ω → Profile S → ℝ) :
    ∑ θ : Fin n → Ω, ∑ s : Profile (fun i ↦ Fin n → S i), ∏ k, f k (θ k) (market s k) =
      ∏ k, ∑ ω, ∑ s, f k ω s := by
  classical
  have h1 : ∀ θ : Fin n → Ω, ∑ s : Profile (fun i ↦ Fin n → S i), ∏ k, f k (θ k) (market s k) =
      ∑ s : Fin n → Profile S, ∏ k, f k (θ k) (s k) := fun θ ↦
    Fintype.sum_equiv (marketEquiv S n) _ _ (fun _ ↦ rfl)
  simp_rw [h1, ← Fintype.sum_prod_type']
  rw [← Fintype.sum_equiv (pairEquiv Ω (Profile S) n).symm
    (fun x : Fin n → Ω × Profile S ↦ ∏ k, (fun k (p : Ω × Profile S) ↦ f k p.1 p.2) k (x k)) _
    (fun _ ↦ rfl), Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]

/-- The law `μ^{⊗ n}` of `n` independent markets: states are independent across markets and
every player observes one signal per market. -/
noncomputable def power (P : Information Ω (Profile S)) (n : ℕ) :
    Information (Fin n → Ω) (Profile (fun i ↦ Fin n → S i)) where
  weight θ s := ∏ k, P.weight (θ k) (market s k)
  nonneg θ s := Finset.prod_nonneg fun k _ ↦ P.nonneg _ _
  total := by
    rw [sum_power_eq (fun _ ↦ P.weight), P.total]
    simp

/-- The replication cost `R_n` with `n` independent markets. -/
noncomputable abbrev marketCost {T : I → Type} [∀ i, Fintype (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (n : ℕ) : ℝ :=
  cost (power P n) (power Q n)

end Power
end PrivateForecast
end
