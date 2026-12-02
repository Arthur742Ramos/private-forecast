module

public import PrivateForecast.Transfer

/-!
# Empirical laws of the market-level triples

For a block `(θ^{1:n}, s^{1:n}, t^{1:n})`, `emp` is the empirical law of the `n` market-level
triples `(θ^k, s^k, t^k)`. This file computes the deviations of `Separation.lean` at the
empirical law and bounds the probability that they exceed a threshold `ξ`
(the two Hoeffding displays in the proof of Theorem 3.2).
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

section Pi
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

/-- Rewrite a block sum as a sum over vectors of market-level pairs. -/
theorem sum_power_pi {U : I → Type} [∀ i, Fintype (U i)] {n : ℕ} (w : Ω → Profile U → ℝ)
    (F : (Fin n → Ω) → Profile (fun i ↦ Fin n → U i) → ℝ) :
    ∑ θ : Fin n → Ω, ∑ u : Profile (fun i ↦ Fin n → U i), (∏ k, w (θ k) (market u k)) * F θ u =
      ∑ x : Fin n → Ω × Profile U, (∏ k, w (x k).1 (x k).2) *
        F (fun k ↦ (x k).1) ((marketEquiv U n).symm (fun k ↦ (x k).2)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ((Equiv.prodCongr (Equiv.refl _) (marketEquiv U n)).trans
    (pairEquiv Ω (Profile U) n)) _ _ (fun _ ↦ rfl)

end Pi

section Emp
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

/-- The empirical law of the market-level triples. -/
def emp {n : ℕ} (θ : Fin n → Ω) (s : Profile (fun i ↦ Fin n → S i))
    (t : Profile (fun i ↦ Fin n → T i)) : Table Ω S T :=
  fun ω a b ↦ (1 / n : ℝ) * ∑ k, if θ k = ω ∧ market s k = a ∧ market t k = b then 1 else 0

omit [DecidableEq I] in
theorem sum_swap3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  rw [show ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c from
    sum_congr rfl fun a _ ↦ Finset.sum_comm]
  exact Finset.sum_comm

omit [DecidableEq I] in
theorem sum_swap4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ d, ∑ a, ∑ b, ∑ c, F a b c d := by
  rw [show ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ d, ∑ b, ∑ c, F a b c d from
    sum_congr rfl fun a _ ↦ sum_swap3 _]
  exact Finset.sum_comm

omit [DecidableEq I] in
private theorem sum_ind_last {β : Type} [Fintype β] [DecidableEq β] (A : Prop) [Decidable A]
    (b₀ : β) : ∑ b, (if A ∧ b₀ = b then (1 : ℝ) else 0) = if A then 1 else 0 := by
  by_cases h : A <;> simp [h]

theorem emp_mem {n : ℕ} (hn : 0 < n) (θ : Fin n → Ω) (s : Profile (fun i ↦ Fin n → S i))
    (t : Profile (fun i ↦ Fin n → T i)) : emp θ s t ∈ simplex Ω S T := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun ω a b ↦ mul_nonneg (by positivity) (sum_nonneg fun k _ ↦ by split <;> norm_num),
    ?_⟩
  unfold emp
  simp_rw [← Finset.mul_sum]
  rw [sum_swap4]
  have : ∀ k, ∑ ω, ∑ a, ∑ b, (if θ k = ω ∧ market s k = a ∧ market t k = b then (1 : ℝ)
      else 0) = 1 := by
    intro k
    simp only [← and_assoc, sum_ind_last]
    simp
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

theorem devS_emp {n : ℕ} (hn : 0 < n) (θ : Fin n → Ω) (s : Profile (fun i ↦ Fin n → S i))
    (t : Profile (fun i ↦ Fin n → T i)) (ω : Ω) (a : Profile S) :
    devS P (emp θ s t) ω a =
      (1 / n : ℝ) * ∑ k, ((if θ k = ω ∧ market s k = a then 1 else 0) - P.weight ω a) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold devS emp
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← and_assoc, sum_ind_last, Finset.sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem devT_emp {n : ℕ} (hn : 0 < n) (θ : Fin n → Ω) (s : Profile (fun i ↦ Fin n → S i))
    (t : Profile (fun i ↦ Fin n → T i)) (ω : Ω) (b : Profile T) :
    devT Q (emp θ s t) ω b =
      (1 / n : ℝ) * ∑ k, ((if θ k = ω ∧ market t k = b then 1 else 0) - Q.weight ω b) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold devT emp
  rw [← Finset.mul_sum, Finset.sum_comm]
  have : ∀ k, ∑ a, (if θ k = ω ∧ market s k = a ∧ market t k = b then (1 : ℝ) else 0) =
      if θ k = ω ∧ market t k = b then 1 else 0 := by
    intro k
    by_cases h1 : θ k = ω <;> by_cases h2 : market t k = b <;> simp [h1, h2]
  simp only [this, Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Player `i`'s simulation deviation at the empirical law, as a function of the state, the
source block and player `i`'s own target block only. -/
def devBblock {n : ℕ} (i : I) (θ : Fin n → Ω) (s : Profile (fun i ↦ Fin n → S i))
    (z : Fin n → T i) (ω : Ω) (a : Profile S) (z₀ : T i) : ℝ :=
  (1 / n : ℝ) * ∑ k, (if s i k = a i ∧ z k = z₀ then 1 else 0) *
    (ownMass P i (a i) * (if θ k = ω ∧ market s k = a then 1 else 0) - P.weight ω a)

theorem devB_emp {n : ℕ} (θ : Fin n → Ω) (s : Profile (fun i ↦ Fin n → S i))
    (t : Profile (fun i ↦ Fin n → T i)) (i : I) (ω : Ω) (a : Profile S) (z₀ : T i) :
    devB P (emp θ s t) i ω a z₀ = devBblock P i θ s (t i) ω a z₀ := by
  have hOwn : ∀ ω' a', qOwn (emp θ s t) i ω' a' z₀ =
      (1 / n : ℝ) * ∑ k, if θ k = ω' ∧ market s k = a' ∧ t i k = z₀ then 1 else 0 := by
    intro ω' a'
    unfold qOwn emp
    simp_rw [← mul_assoc, mul_comm _ (1 / (n : ℝ)), mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (market t k)]
    · simp only [and_true]
      by_cases h : θ k = ω' ∧ market s k = a'
      · by_cases h3 : t i k = z₀
        · simp only [ite_eq_left h, ite_eq_left (show θ k = ω' ∧ market s k = a' ∧ t i k = z₀ from
            ⟨h.1, h.2, h3⟩), ite_eq_left (show market t k i = z₀ from h3)]
          ring
        · simp only [ite_eq_right (show ¬ (θ k = ω' ∧ market s k = a' ∧ t i k = z₀) from
            fun h' ↦ h3 h'.2.2), ite_eq_right (show ¬ market t k i = z₀ from h3)]
          ring
      · simp only [ite_eq_right h, ite_eq_right (show ¬ (θ k = ω' ∧ market s k = a' ∧ t i k = z₀) from
          fun h' ↦ h ⟨h'.1, h'.2.1⟩)]
        ring
    · intro b _ hb
      have : ¬ (market t k = b) := fun h ↦ hb h.symm
      simp [this]
    · simp
  have hPair : qPair (emp θ s t) i (a i) z₀ =
      (1 / n : ℝ) * ∑ k, if s i k = a i ∧ t i k = z₀ then 1 else 0 := by
    unfold qPair
    simp_rw [hOwn]
    simp_rw [← mul_assoc, mul_comm _ (1 / (n : ℝ)), mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [sum_swap3]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (θ k)]
    · rw [Finset.sum_eq_single (market s k)]
      · by_cases h1 : s i k = a i <;> by_cases h2 : t i k = z₀ <;> simp [h1, h2, market]
      · intro a' _ ha
        have : ¬ (market s k = a') := fun h ↦ ha h.symm
        simp [this]
      · simp
    · intro ω' _ hω
      refine sum_eq_zero fun a' _ ↦ ?_
      have : ¬ (θ k = ω') := fun h ↦ hω h.symm
      simp [this]
    · simp
  unfold devB devBblock
  rw [hOwn, hPair]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases h3 : t i k = z₀
  · by_cases h1 : θ k = ω ∧ market s k = a
    · have h2 : s i k = a i := congrFun h1.2 i
      simp only [ite_eq_left (show θ k = ω ∧ market s k = a ∧ t i k = z₀ from ⟨h1.1, h1.2, h3⟩),
        ite_eq_left (show s i k = a i ∧ t i k = z₀ from ⟨h2, h3⟩), ite_eq_left h1]
      ring
    · simp only [ite_eq_right (show ¬ (θ k = ω ∧ market s k = a ∧ t i k = z₀) from
        fun h ↦ h1 ⟨h.1, h.2.1⟩), ite_eq_right h1]
      ring
  · simp only [ite_eq_right (show ¬ (θ k = ω ∧ market s k = a ∧ t i k = z₀) from fun h ↦ h3 h.2.2),
      ite_eq_right (show ¬ (s i k = a i ∧ t i k = z₀) from fun h ↦ h3 h.2)]
    ring

end Emp
end PrivateForecast
end
