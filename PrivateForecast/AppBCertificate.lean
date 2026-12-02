module

public import PrivateForecast.LeadingExample

/-!
# LP certificates for `η` (Appendix B)

`η(μ, ν)` is the value of the linear program of Appendix B. This file provides reusable
primal and dual certificates for it.

* Dual (lower bound), `sum_weighted_simError_ge`: given weights `w_i ≥ 0`, test functions
  `F_i(θ, s, z) ∈ [0, w_i]`, potentials `φ(θ, s)`, `ψ(θ, t)` and kernel bounds `κ_i(r)` with
  - `φ(θ, s) + ψ(θ, t) ≤ ∑_i F_i(θ, s, t_i)` for every `(θ, s, t)`, and
  - `∑_{θ, s : s_i = r} F_i(θ, s, z) μ(θ, s) ≤ κ_i(r)` for every `(i, r, z)`,
  every coupling `γ` and every family of private kernels satisfy
  `∑ φ μ + ∑ ψ ν - ∑_{i, r} κ_i(r) ≤ ∑_i w_i e_i(γ, g_i)`.
  With `∑_i w_i = 1` this gives `η ≥ ∑ φ μ + ∑ ψ ν - ∑ κ` (`le_eta_of_certificate`).
* Primal (upper bound): `QIS.IndependentProduct.eta_le_feasible`.

All remaining conditions are finite and are checked by kernel computation in `ℚ` in the
files that use this one.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

section Certificate
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
  {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}

/-- The signed difference between the law of `(θ, s, t_i)` under the coupling and `μ ⊗ g_i`. -/
def simDiff (C : Coupling P Q) (i : I) (g : S i → Law (T i)) (θ : Ω) (s : Profile S)
    (z : T i) : ℝ :=
  (∑ t, if t i = z then C.weight θ s t else 0) - g (s i) z * P.weight θ s

omit [∀ i, DecidableEq (S i)] in
theorem sum_simDiff (C : Coupling P Q) (i : I) (g : S i → Law (T i)) (θ : Ω) (s : Profile S) :
    ∑ z, simDiff C i g θ s z = 0 := by
  unfold simDiff
  rw [sum_sub_distrib, sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, C.left, ← sum_mul]
  have := (g (s i)).sum_one
  unfold mass at this
  rw [this, one_mul, sub_self]

/-- A test with values in `[0, w]` bounds `w` times the simulation error. -/
theorem test_le_simError (C : Coupling P Q) (i : I) (g : S i → Law (T i)) (w : ℝ)
    (F : Ω → Profile S → T i → ℝ) (hF : ∀ θ s z, 0 ≤ F θ s z ∧ F θ s z ≤ w) :
    ∑ θ, ∑ s, ∑ z, F θ s z * simDiff C i g θ s z ≤ w * simError C i g := by
  have hpt : ∀ θ s z, F θ s z * simDiff C i g θ s z ≤
      w * ((|simDiff C i g θ s z| + simDiff C i g θ s z) / 2) := by
    intro θ s z
    obtain ⟨h0, h1⟩ := hF θ s z
    rcases le_or_gt 0 (simDiff C i g θ s z) with h | h
    · rw [abs_of_nonneg h]
      nlinarith
    · rw [abs_of_neg h]
      nlinarith
  have hsum : ∑ θ, ∑ s, ∑ z, simDiff C i g θ s z = 0 := by
    simp [sum_simDiff]
  calc ∑ θ, ∑ s, ∑ z, F θ s z * simDiff C i g θ s z
      ≤ ∑ θ, ∑ s, ∑ z, w * ((|simDiff C i g θ s z| + simDiff C i g θ s z) / 2) :=
        sum_le_sum fun θ _ ↦ sum_le_sum fun s _ ↦ sum_le_sum fun z _ ↦ hpt θ s z
    _ = w * ((∑ θ, ∑ s, ∑ z, |simDiff C i g θ s z| +
          ∑ θ, ∑ s, ∑ z, simDiff C i g θ s z) / 2) := by
        simp only [← mul_sum, ← sum_div, ← sum_add_distrib]
    _ = w * simError C i g := by
        rw [hsum, add_zero, simError_eq]
        rfl

omit [∀ i, DecidableEq (S i)] in
/-- Coupling part of the dual: `∑ γ ∑_i F_i ≥ ∑ φ μ + ∑ ψ ν`. -/
theorem coupling_term_ge (C : Coupling P Q) (F : ∀ i, Ω → Profile S → T i → ℝ)
    (φ : Ω → Profile S → ℝ) (ψ : Ω → Profile T → ℝ)
    (hpt : ∀ θ s t, φ θ s + ψ θ t ≤ ∑ i, F i θ s (t i)) :
    ∑ θ, ∑ s, φ θ s * P.weight θ s + ∑ θ, ∑ t, ψ θ t * Q.weight θ t ≤
      ∑ i, ∑ θ, ∑ s, ∑ z, F i θ s z * (∑ t, if t i = z then C.weight θ s t else 0) := by
  have e1 : ∑ i, ∑ θ, ∑ s, ∑ z, F i θ s z * (∑ t, if t i = z then C.weight θ s t else 0) =
      ∑ θ, ∑ s, ∑ t, (∑ i, F i θ s (t i)) * C.weight θ s t := by
    have : ∀ i θ s, ∑ z, F i θ s z * (∑ t, if t i = z then C.weight θ s t else 0) =
        ∑ t, F i θ s (t i) * C.weight θ s t := by
      intro i θ s
      simp only [mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      simp
    simp only [this, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun θ _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sum_comm]
  have e2 : ∑ θ, ∑ s, φ θ s * P.weight θ s + ∑ θ, ∑ t, ψ θ t * Q.weight θ t =
      ∑ θ, ∑ s, ∑ t, (φ θ s + ψ θ t) * C.weight θ s t := by
    simp only [add_mul, sum_add_distrib]
    congr 1
    · simp only [← mul_sum, C.left]
    · refine sum_congr rfl fun θ _ ↦ ?_
      rw [sum_comm]
      simp only [← mul_sum, C.right]
  rw [e1, e2]
  exact sum_le_sum fun θ _ ↦ sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦
    mul_le_mul_of_nonneg_right (hpt θ s t) (C.nonneg θ s t)

omit [∀ i, DecidableEq (T i)] in
/-- Kernel part of the dual. -/
theorem kernel_term_le (i : I) (g : S i → Law (T i)) (F : Ω → Profile S → T i → ℝ)
    (κ : S i → ℝ)
    (hker : ∀ r z, ∑ θ, ∑ s, (if s i = r then F θ s z * P.weight θ s else 0) ≤ κ r) :
    ∑ θ, ∑ s, ∑ z, F θ s z * (g (s i) z * P.weight θ s) ≤ ∑ r, κ r := by
  have h1 : ∀ θ s z, F θ s z * (g (s i) z * P.weight θ s) =
      ∑ r, g r z * (if s i = r then F θ s z * P.weight θ s else 0) := by
    intro θ s z
    rw [Finset.sum_eq_single (s i)]
    · simp only [ite_true]; ring
    · intro r _ hr; simp [Ne.symm hr]
    · simp
  have e : ∑ θ, ∑ s, ∑ z, F θ s z * (g (s i) z * P.weight θ s) =
      ∑ r, ∑ z, g r z * ∑ θ, ∑ s, (if s i = r then F θ s z * P.weight θ s else 0) := by
    simp only [h1, mul_sum]
    calc _ = ∑ θ, ∑ s, ∑ r, ∑ z, g r z * (if s i = r then F θ s z * P.weight θ s else 0) :=
          sum_congr rfl fun θ _ ↦ sum_congr rfl fun s _ ↦ sum_comm
      _ = ∑ θ, ∑ r, ∑ s, ∑ z, g r z * (if s i = r then F θ s z * P.weight θ s else 0) :=
          sum_congr rfl fun θ _ ↦ sum_comm
      _ = ∑ r, ∑ θ, ∑ s, ∑ z, g r z * (if s i = r then F θ s z * P.weight θ s else 0) :=
          sum_comm
      _ = ∑ r, ∑ θ, ∑ z, ∑ s, g r z * (if s i = r then F θ s z * P.weight θ s else 0) :=
          sum_congr rfl fun r _ ↦ sum_congr rfl fun θ _ ↦ sum_comm
      _ = _ := sum_congr rfl fun r _ ↦ sum_comm
  rw [e]
  calc ∑ r, ∑ z, g r z * ∑ θ, ∑ s, (if s i = r then F θ s z * P.weight θ s else 0)
      ≤ ∑ r, ∑ z, g r z * κ r :=
        sum_le_sum fun r _ ↦ sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (hker r z) ((g r).nonneg z)
    _ = ∑ r, κ r := by
        refine sum_congr rfl fun r _ ↦ ?_
        rw [← sum_mul]
        have := (g r).sum_one
        unfold mass at this
        rw [this, one_mul]

/-- **LP dual certificate.** For every coupling and all private kernels, a weighted sum of
simulation errors is at least the value of the certificate. -/
theorem sum_weighted_simError_ge (C : Coupling P Q) (g : ∀ i, S i → Law (T i)) (w : I → ℝ)
    (F : ∀ i, Ω → Profile S → T i → ℝ) (φ : Ω → Profile S → ℝ) (ψ : Ω → Profile T → ℝ)
    (κ : ∀ i, S i → ℝ)
    (hF : ∀ i θ s z, 0 ≤ F i θ s z ∧ F i θ s z ≤ w i)
    (hpt : ∀ θ s t, φ θ s + ψ θ t ≤ ∑ i, F i θ s (t i))
    (hker : ∀ i r z, ∑ θ, ∑ s, (if s i = r then F i θ s z * P.weight θ s else 0) ≤ κ i r) :
    ∑ θ, ∑ s, φ θ s * P.weight θ s + ∑ θ, ∑ t, ψ θ t * Q.weight θ t - ∑ i, ∑ r, κ i r ≤
      ∑ i, w i * simError C i (g i) := by
  have hc := coupling_term_ge C F φ ψ hpt
  have hk : ∀ i, ∑ θ, ∑ s, ∑ z, F i θ s z * (g i (s i) z * P.weight θ s) ≤ ∑ r, κ i r :=
    fun i ↦ kernel_term_le i (g i) (F i) (κ i) (hker i)
  have ht : ∀ i, ∑ θ, ∑ s, ∑ z, F i θ s z * simDiff C i (g i) θ s z ≤ w i * simError C i (g i) :=
    fun i ↦ test_le_simError C i (g i) (w i) (F i) (hF i)
  have hsplit : ∀ i, ∑ θ, ∑ s, ∑ z, F i θ s z * simDiff C i (g i) θ s z =
      ∑ θ, ∑ s, ∑ z, F i θ s z * (∑ t, if t i = z then C.weight θ s t else 0) -
        ∑ θ, ∑ s, ∑ z, F i θ s z * (g i (s i) z * P.weight θ s) := by
    intro i
    simp only [simDiff, mul_sub, sum_sub_distrib]
  have h1 := sum_le_sum fun i (_ : i ∈ univ) ↦ ht i
  have h2 := sum_le_sum fun i (_ : i ∈ univ) ↦ hk i
  simp only [hsplit, sum_sub_distrib] at h1
  linarith

/-- **LP dual certificate for `η`.** -/
theorem le_eta_of_certificate [Nonempty I] (ft : ∀ i, Law (T i)) (C₀ : Coupling P Q) (v : ℝ)
    (w : I → ℝ)
    (F : ∀ i, Ω → Profile S → T i → ℝ) (φ : Ω → Profile S → ℝ) (ψ : Ω → Profile T → ℝ)
    (κ : ∀ i, S i → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hF : ∀ i θ s z, 0 ≤ F i θ s z ∧ F i θ s z ≤ w i)
    (hpt : ∀ θ s t, φ θ s + ψ θ t ≤ ∑ i, F i θ s (t i))
    (hker : ∀ i r z, ∑ θ, ∑ s, (if s i = r then F i θ s z * P.weight θ s else 0) ≤ κ i r)
    (hv : v ≤ ∑ θ, ∑ s, φ θ s * P.weight θ s + ∑ θ, ∑ t, ψ θ t * Q.weight θ t -
      ∑ i, ∑ r, κ i r) :
    v ≤ eta P Q := by
  refine le_csInf (Comparison.free_nonempty _ _ _ _ ft C₀) ?_
  rintro e ⟨-, C, g, hg⟩
  have h := sum_weighted_simError_ge C g w F φ ψ κ hF hpt hker
  have h2 : ∑ i, w i * simError C i (g i) ≤ ∑ i, w i * e :=
    sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hg i) (hw0 i)
  rw [← sum_mul, hw1, one_mul] at h2
  linarith

end Certificate

/-! ## Packed rational tables

Certificate tables are stored as one natural number per row (elaborating long list literals
of rationals is slow); entry `c` of a row is `((row >>> (w c)) % 2^w - O) / D`. These
definitions are evaluated by the kernel (`decide +kernel`, GMP-accelerated `Nat` arithmetic). -/

/-- The `k`-th `w`-bit digit of `N`. -/
def entry (N w k : ℕ) : ℕ := (N >>> (w * k)) % 2 ^ w

/-- Entry `(r, c)` of a packed table with digit width `w`, offset `O` and denominator `D`. -/
def lookQ (tbl : List ℕ) (w : ℕ) (O : ℤ) (D : ℕ) (r c : ℕ) : ℚ :=
  (((entry (tbl.getD r 0) w c : ℤ) - O : ℤ) : ℚ) / D

end PrivateForecast
