module

public import PrivateForecast.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear programs with rational data have rational optimal values

A self-contained finite-dimensional fact used for the rationality of the covering value
`β(𝒞)` (Section 3.1 of the paper: "`β` is the value of a finite linear program with `0`–`1`
coefficients; in particular `L` is rational").

* `PrivateForecast.LP.rat_of_injective`: a real solution of a rational linear system whose real
  kernel is trivial has rational coordinates (via the Gram matrix `AᵀA` and its determinant).
* `PrivateForecast.LP.rat_value_of_isMax`: if the polyhedron `{x | A x ≤ b}` (rational `A`, `b`)
  contains no line and the rational linear objective `c · x` attains its maximum on it, then
  the maximum value is rational. The proof moves an optimal point to one with a maximal set of
  tight constraints (a vertex).
-/

@[expose] public section


open scoped BigOperators
open Finset Matrix

noncomputable section
namespace PrivateForecast
namespace LP

variable {n : Type} [Fintype n]

/-- The real linear form with rational coefficients `a`. -/
def lin (a : n → ℚ) (x : n → ℝ) : ℝ := ∑ j, (a j : ℝ) * x j

theorem lin_add_smul (a : n → ℚ) (x e : n → ℝ) (t : ℝ) :
    lin a (x + t • e) = lin a x + t * lin a e := by
  simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem lin_neg (a : n → ℚ) (e : n → ℝ) : lin a (-e) = -lin a e := by
  simp [lin, Finset.sum_neg_distrib]

/-- A real solution of a rational linear system with trivial real kernel is rational. -/
theorem rat_of_injective [DecidableEq n] {K : Type} [Fintype K] (a : K → n → ℚ) (b : K → ℚ)
    (x : n → ℝ) (hx : ∀ k, lin (a k) x = b k)
    (hker : ∀ d : n → ℝ, (∀ k, lin (a k) d = 0) → d = 0) :
    ∃ y : n → ℚ, ∀ j, x j = y j := by
  classical
  let N : Matrix n n ℚ := fun i j ↦ ∑ k, a k i * a k j
  let NR : Matrix n n ℝ := (Rat.castHom ℝ).mapMatrix N
  have hNR : ∀ i j, NR i j = ∑ k, (a k i : ℝ) * a k j := by
    intro i j
    change ((∑ k, a k i * a k j : ℚ) : ℝ) = _
    push_cast; rfl
  have hNRv : ∀ (v : n → ℝ) i, (NR *ᵥ v) i = ∑ k, (a k i : ℝ) * lin (a k) v := by
    intro v i
    simp only [Matrix.mulVec, dotProduct, hNR, lin, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hinj : ∀ v : n → ℝ, NR *ᵥ v = 0 → v = 0 := by
    intro v hv
    apply hker
    have hsq : ∑ k, (lin (a k) v) ^ 2 = 0 := by
      have h1 : ∑ i, v i * (NR *ᵥ v) i = 0 := by simp [hv]
      rw [← h1]
      simp only [hNRv, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [lin, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (lin (a k) v))).mp hsq k
      (mem_univ k)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hdetR : NR.det ≠ 0 := by
    intro h
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    exact hv0 (hinj v hv)
  have hdet : N.det ≠ 0 := by
    intro h
    apply hdetR
    simp only [NR, ← RingHom.map_det, h, map_zero]
  let c : n → ℚ := fun i ↦ ∑ k, a k i * b k
  let y : n → ℚ := N⁻¹ *ᵥ c
  have hy : N *ᵥ y = c := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  refine ⟨y, fun j ↦ ?_⟩
  have hdiff : x - (fun j ↦ (y j : ℝ)) = 0 := by
    apply hinj
    ext i
    have h1 : (NR *ᵥ x) i = ∑ k, (a k i : ℝ) * b k := by
      rw [hNRv]; simp only [hx]
    have h2 : (NR *ᵥ (fun j ↦ (y j : ℝ))) i = ∑ k, (a k i : ℝ) * b k := by
      have := RingHom.map_mulVec (Rat.castHom ℝ) N y i
      simp only [hy] at this
      simp only [NR, RingHom.mapMatrix_apply]
      change _ = _ at this
      rw [show (fun j ↦ (y j : ℝ)) = (Rat.castHom ℝ) ∘ y from rfl, ← this]
      simp [c]
    simp only [Matrix.mulVec_sub, Pi.sub_apply, h1, h2, sub_self, Pi.zero_apply]
  have := congrFun hdiff j
  simp only [Pi.sub_apply, Pi.zero_apply] at this
  linarith

variable {K : Type} [Fintype K] (a : K → n → ℚ) (b : K → ℚ)

/-- Feasibility for the polyhedron `{x | ∀ k, a k · x ≤ b k}`. -/
def Feas (x : n → ℝ) : Prop := ∀ k, lin (a k) x ≤ b k

open Classical in
/-- The tight constraints at `x`. -/
def tight (x : n → ℝ) : Finset K := univ.filter fun k ↦ lin (a k) x = b k

/-- One step from a feasible point along a direction that keeps every tight constraint tight:
a positive step stays feasible, and if some constraint increases along the direction, the step
can be chosen so that one such constraint becomes tight. -/
theorem step {x : n → ℝ} (hx : Feas a b x) (e : n → ℝ)
    (he : ∀ k ∈ tight a b x, lin (a k) e = 0) :
    ∃ t : ℝ, 0 < t ∧ Feas a b (x + t • e) ∧
      ((∃ k, 0 < lin (a k) e) → ∃ k, 0 < lin (a k) e ∧ lin (a k) (x + t • e) = b k) := by
  classical
  let pos : Finset K := univ.filter fun k ↦ 0 < lin (a k) e
  have hslack : ∀ k ∈ pos, 0 < (b k - lin (a k) x) / lin (a k) e := by
    intro k hk
    have hk' : 0 < lin (a k) e := (mem_filter.mp hk).2
    have hnt : k ∉ tight a b x := fun h ↦ by linarith [he k h]
    have : lin (a k) x ≠ b k := fun h ↦ hnt (by simp [tight, h])
    exact div_pos (by linarith [(hx k).lt_of_ne this]) hk'
  by_cases hp : pos.Nonempty
  · obtain ⟨k₀, hk₀, hmin⟩ := pos.exists_min_image (fun k ↦ (b k - lin (a k) x) / lin (a k) e) hp
    set t := (b k₀ - lin (a k₀) x) / lin (a k₀) e with ht
    refine ⟨t, hslack k₀ hk₀, fun k ↦ ?_, fun _ ↦ ⟨k₀, (mem_filter.mp hk₀).2, ?_⟩⟩
    · rw [lin_add_smul]
      by_cases hk : 0 < lin (a k) e
      · have hkp : k ∈ pos := mem_filter.mpr ⟨mem_univ _, hk⟩
        have := hmin k hkp
        rw [le_div_iff₀ hk] at this
        linarith
      · push Not at hk
        nlinarith [hx k, hslack k₀ hk₀]
    · rw [lin_add_smul, ht]
      have : lin (a k₀) e ≠ 0 := (mem_filter.mp hk₀).2.ne'
      field_simp
      ring
  · refine ⟨1, one_pos, fun k ↦ ?_, fun ⟨k, hk⟩ ↦ absurd ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩ hp⟩
    rw [lin_add_smul]
    have : ¬ 0 < lin (a k) e := fun h ↦ hp ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    push Not at this
    linarith [hx k]

/-- **Rational optimal value.** If the polyhedron `{x | A x ≤ b}` with rational data contains no
line (`A d = 0 → d = 0`) and the rational objective `c · x` attains its maximum at `x`, then
the maximum value is rational. -/
theorem rat_value_of_isMax [DecidableEq n] (c : n → ℚ)
    (hpt : ∀ d : n → ℝ, (∀ k, lin (a k) d = 0) → d = 0)
    (x : n → ℝ) (hx : Feas a b x) (hmax : ∀ y, Feas a b y → lin c y ≤ lin c x) :
    ∃ q : ℚ, lin c x = q := by
  classical
  -- downward induction on the number of non-tight constraints
  suffices H : ∀ m : ℕ, ∀ y, Feas a b y → lin c y = lin c x →
      Fintype.card K - (tight a b y).card = m → ∃ q : ℚ, lin c y = q from
    H _ x hx rfl rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro y hy hval hm
  by_cases hker : ∀ d : n → ℝ, (∀ k ∈ tight a b y, lin (a k) d = 0) → d = 0
  · -- `y` is the unique solution of its tight system
    obtain ⟨z, hz⟩ := rat_of_injective (K := {k // k ∈ tight a b y}) (fun k ↦ a k.1)
      (fun k ↦ b k.1) y (fun k ↦ (mem_filter.mp k.2).2)
      (fun d hd ↦ hker d fun k hk ↦ hd ⟨k, hk⟩)
    refine ⟨∑ j, c j * z j, ?_⟩
    simp only [lin, hz]
    push_cast
    rfl
  · push Not at hker
    obtain ⟨d, hdT, hd0⟩ := hker
    have hk : ∃ k, lin (a k) d ≠ 0 := by
      by_contra h
      push Not at h
      exact hd0 (hpt d h)
    obtain ⟨k₁, hk₁⟩ := hk
    -- choose the sign so that constraint `k₁` increases
    obtain ⟨e, heT, hek⟩ : ∃ e : n → ℝ, (∀ k ∈ tight a b y, lin (a k) e = 0) ∧
        0 < lin (a k₁) e := by
      rcases lt_or_gt_of_ne hk₁ with h | h
      · exact ⟨-d, fun k hk ↦ by rw [lin_neg, hdT k hk, neg_zero], by rw [lin_neg]; linarith⟩
      · exact ⟨d, hdT, h⟩
    -- the objective is constant along `e`
    have hce : lin c e = 0 := by
      obtain ⟨t, ht, hf, -⟩ := step a b hy e heT
      obtain ⟨t', ht', hf', -⟩ := step a b hy (-e)
        (fun k hk ↦ by rw [lin_neg, heT k hk, neg_zero])
      have h1 := hmax _ hf
      have h2 := hmax _ hf'
      rw [lin_add_smul] at h1 h2
      rw [lin_neg] at h2
      have : t * lin c e ≤ 0 := by linarith
      have : t' * (-lin c e) ≤ 0 := by linarith
      have h3 : lin c e ≤ 0 := by nlinarith
      have h4 : 0 ≤ lin c e := by nlinarith
      linarith
    obtain ⟨t, -, hf, htight⟩ := step a b hy e heT
    obtain ⟨k₂, hk₂, hk₂t⟩ := htight ⟨k₁, hek⟩
    set y' := y + t • e
    have hval' : lin c y' = lin c x := by
      simp only [y', lin_add_smul, hce, mul_zero, add_zero, hval]
    have hsub : tight a b y ⊆ tight a b y' := by
      intro k hk
      simp only [tight, mem_filter, mem_univ, true_and] at hk ⊢
      simp only [y', lin_add_smul, heT k (by simp [tight, hk]), mul_zero, add_zero, hk]
    have hnot : k₂ ∉ tight a b y := fun h ↦ by linarith [heT k₂ h]
    have hin : k₂ ∈ tight a b y' := by simp [tight, hk₂t]
    have hlt : (tight a b y).card < (tight a b y').card :=
      Finset.card_lt_card ⟨hsub, fun h ↦ hnot (h hin)⟩
    have hle : (tight a b y').card ≤ Fintype.card K := card_le_univ _
    obtain ⟨q, hq⟩ := IH _ (by omega) y' hf hval' rfl
    exact ⟨q, hval.trans (hval'.symm.trans hq)⟩

end LP
end PrivateForecast
end
