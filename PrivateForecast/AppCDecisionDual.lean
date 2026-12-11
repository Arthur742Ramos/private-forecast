module

public import PrivateForecast.AppCDecision

/-!
# Private decision problems: the dual form, the lower bound and attainment

Continuation of `PrivateForecast/AppCDecision.lean`.

* `sourceScore P i f = W_i(f) = Σ_{sᵢ} max_z Σ_θ μ̄ᵢ(θ, sᵢ) f(θ, z)` and
  `pairScore C i f = E_{γ̄ᵢ} f`.
* `score_sub_le_decError`: `E_{γ̄ᵢ} f - W_i(f) ≤ D_i(γ)` for every test `f` with values in
  `[0, 1]`.
* `quadratic_condIndep`: an algebraic form of the strict-convexity argument used for the
  "only if" half of part (d).
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace Decision
open QIS

/-! ### A Cauchy–Schwarz deviation identity -/

section Quadratic

/-- `b (a / b - c)² = a² / b - 2 c a + c² b`, also when `b = 0 = a`. -/
theorem dev_term (a b c : ℝ) (hab : b = 0 → a = 0) :
    b * (a / b - c) ^ 2 = a ^ 2 / b - 2 * c * a + c ^ 2 * b := by
  by_cases hb : b = 0
  · simp [hb, hab hb]
  · field_simp
    ring

/-- `Σ a²/b - (Σ a)²/(Σ b) = Σ b (a/b - Σa/Σb)²` for `b ≥ 0`, with `a = 0` where `b = 0`. -/
theorem dev_identity {K : Type} [Fintype K] (a b : K → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hab : ∀ k, b k = 0 → a k = 0) :
    ∑ k, a k ^ 2 / b k - (∑ k, a k) ^ 2 / ∑ k, b k =
      ∑ k, b k * (a k / b k - (∑ k, a k) / ∑ k, b k) ^ 2 := by
  set A := ∑ k, a k
  set B := ∑ k, b k
  rw [sum_congr rfl fun k _ ↦ dev_term (a k) (b k) (A / B) (hab k), sum_add_distrib,
    sum_sub_distrib, ← mul_sum, ← mul_sum]
  by_cases hB : B = 0
  · have hb0 : ∀ k, b k = 0 := fun k ↦
      (sum_eq_zero_iff_of_nonneg fun k _ ↦ hb k).mp hB k (mem_univ k)
    have hA : A = 0 := sum_eq_zero fun k _ ↦ hab k (hb0 k)
    rw [hA, hB]; simp
  · field_simp
    ring

/-- `(a h)² / (m h) = h · a² / m` for `h ≥ 0`. -/
theorem sq_div_scale (a m h : ℝ) : (a * h) ^ 2 / (m * h) = h * (a ^ 2 / m) := by
  by_cases hh : h = 0
  · simp [hh]
  by_cases hm : m = 0
  · simp [hm]
  field_simp

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y]

/-- **Garbling that preserves the joint law forces conditional independence.** Let `a(θ, x)` be
a joint law of the state and an old signal and `q(θ, (x, y))` a joint law of the state, the old
signal and a new signal, with marginal `a` on `(θ, x)`. If `q` is also obtained from `a` by a
kernel `h : X → Δ(X × Y)`, then `y` is conditionally independent of `θ` given `x`:
`q(θ, x, y) · a(x) = a(θ, x) · q(x, y)`.

The proof compares `Ψ(r) = Σ_z Σ_θ r(θ, z)² / r(z)` for `a` and `q`. Merging cells (`q ↦ a`)
and garbling (`a ↦ q`) can only lower `Ψ` (`dev_identity`), so both are equalities, and the
equality case of `dev_identity` is the claim. This is the strict-convexity argument for
`Φ(p) = Σ_θ p(θ)²` in algebraic form. -/
theorem quadratic_condIndep (a : Ω → X → ℝ) (q : Ω → X × Y → ℝ) (ha : ∀ θ x, 0 ≤ a θ x)
    (hq : ∀ θ z, 0 ≤ q θ z) (hmarg : ∀ θ x, ∑ y, q θ (x, y) = a θ x) (h : X → Law (X × Y))
    (hgar : ∀ θ z, q θ z = ∑ x, a θ x * h x z) (θ : Ω) (x : X) (y : Y) :
    q θ (x, y) * ∑ θ', a θ' x = a θ x * ∑ θ', q θ' (x, y) := by
  obtain ⟨ma, hma⟩ : ∃ ma : X → ℝ, ma = fun x ↦ ∑ θ', a θ' x := ⟨_, rfl⟩
  obtain ⟨mq, hmq⟩ : ∃ mq : X × Y → ℝ, mq = fun z ↦ ∑ θ', q θ' z := ⟨_, rfl⟩
  have hmq0 (z) : 0 ≤ mq z := hmq ▸ sum_nonneg fun θ _ ↦ hq θ z
  have hq_le (θ z) : q θ z ≤ mq z := hmq ▸ single_le_sum (fun θ _ ↦ hq θ z) (mem_univ θ)
  have ha_le (θ x) : a θ x ≤ ma x := hma ▸ single_le_sum (fun θ _ ↦ ha θ x) (mem_univ θ)
  have hsum_mq (x : X) : ∑ y, mq (x, y) = ma x := by
    subst hmq hma
    rw [sum_comm]
    exact sum_congr rfl fun θ _ ↦ hmarg θ x
  -- merging: the deviation terms
  let E (θ : Ω) (x : X) (y : Y) : ℝ := mq (x, y) * (q θ (x, y) / mq (x, y) - a θ x / ma x) ^ 2
  have hE0 (θ x y) : 0 ≤ E θ x y := mul_nonneg (hmq0 _) (sq_nonneg _)
  have hmerge (θ : Ω) (x : X) :
      ∑ y, q θ (x, y) ^ 2 / mq (x, y) - a θ x ^ 2 / ma x = ∑ y, E θ x y := by
    have := dev_identity (fun y ↦ q θ (x, y)) (fun y ↦ mq (x, y)) (fun y ↦ hmq0 _)
      (fun y h0 ↦ le_antisymm (h0 ▸ hq_le θ (x, y)) (hq θ (x, y)))
    simp only [hmarg θ x, hsum_mq x] at this
    exact this
  -- garbling: `Ψ(q) ≤ Ψ(a)`
  have hgarb (θ : Ω) (z : X × Y) :
      q θ z ^ 2 / mq z ≤ ∑ x, h x z * (a θ x ^ 2 / ma x) := by
    have hB : ∑ x, ma x * h x z = mq z := by
      subst hma hmq
      simp only [sum_mul, hgar]
      exact sum_comm
    have hd := dev_identity (fun x ↦ a θ x * h x z) (fun x ↦ ma x * h x z)
      (fun x ↦ mul_nonneg ((ha θ x).trans (ha_le θ x)) ((h x).nonneg z))
      (fun x h0 ↦ by
        rcases mul_eq_zero.mp h0 with h1 | h1
        · rw [le_antisymm (h1 ▸ ha_le θ x) (ha θ x), zero_mul]
        · rw [h1, mul_zero])
    rw [← hgar θ z, hB] at hd
    have hnn : 0 ≤ ∑ x, ma x * h x z *
        (a θ x * h x z / (ma x * h x z) - q θ z / mq z) ^ 2 :=
      sum_nonneg fun x _ ↦ mul_nonneg (mul_nonneg ((ha θ x).trans (ha_le θ x))
        ((h x).nonneg z)) (sq_nonneg _)
    have : ∑ x, (a θ x * h x z) ^ 2 / (ma x * h x z) = ∑ x, h x z * (a θ x ^ 2 / ma x) :=
      sum_congr rfl fun x _ ↦ sq_div_scale _ _ _
    linarith
  have hΨ : ∑ θ, ∑ x, ∑ y, q θ (x, y) ^ 2 / mq (x, y) ≤ ∑ θ, ∑ x, a θ x ^ 2 / ma x := by
    refine sum_le_sum fun θ _ ↦ ?_
    calc ∑ x, ∑ y, q θ (x, y) ^ 2 / mq (x, y)
          = ∑ z : X × Y, q θ z ^ 2 / mq z := by rw [Fintype.sum_prod_type]
      _ ≤ ∑ z : X × Y, ∑ x, h x z * (a θ x ^ 2 / ma x) := sum_le_sum fun z _ ↦ hgarb θ z
      _ = ∑ x, (∑ z, h x z) * (a θ x ^ 2 / ma x) := by rw [sum_comm]; simp only [sum_mul]
      _ = ∑ x, a θ x ^ 2 / ma x := by
          refine sum_congr rfl fun x _ ↦ ?_
          have := (h x).sum_one; unfold mass at this; rw [this, one_mul]
  have hzero : ∑ θ, ∑ x, ∑ y, E θ x y = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun θ _ ↦ sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
      hE0 θ x y)
    have : ∑ θ, ∑ x, ∑ y, E θ x y =
        ∑ θ, ∑ x, ∑ y, q θ (x, y) ^ 2 / mq (x, y) - ∑ θ, ∑ x, a θ x ^ 2 / ma x := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun θ _ ↦ ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ ↦ (hmerge θ x).symm
    linarith
  have hE : E θ x y = 0 := by
    have h1 := (sum_eq_zero_iff_of_nonneg fun θ _ ↦ sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
      hE0 θ x y).mp hzero θ (mem_univ θ)
    have h2 := (sum_eq_zero_iff_of_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
      hE0 θ x y).mp h1 x (mem_univ x)
    exact (sum_eq_zero_iff_of_nonneg fun y _ ↦ hE0 θ x y).mp h2 y (mem_univ y)
  suffices q θ (x, y) * ma x = a θ x * mq (x, y) by subst hma hmq; exact this
  by_cases hm : mq (x, y) = 0
  · rw [hm, le_antisymm (hm ▸ hq_le θ (x, y)) (hq θ (x, y))]; ring
  · have hpos : 0 < mq (x, y) := lt_of_le_of_ne (hmq0 _) (Ne.symm hm)
    have hma_pos : 0 < ma x := lt_of_lt_of_le hpos (by
      rw [← hsum_mq x]; exact single_le_sum (fun y _ ↦ hmq0 (x, y)) (mem_univ y))
    have hsq : (q θ (x, y) / mq (x, y) - a θ x / ma x) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hE with h0 | h0
      · exact absurd h0 hm
      · exact h0
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
    rw [sub_eq_zero, div_eq_div_iff hm hma_pos.ne'] at this
    linarith

end Quadratic

/-! ### Scores -/

section Scores
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]

/-- The prior-weighted score of the report `z` at the old signal `x`:
`Σ_θ μ̄ᵢ(θ, x) f(θ, z)`. -/
def rowScore (P : Information Ω (Profile S)) (i : I) (f : Ω × (S i × T i) → ℝ) (x : S i)
    (z : S i × T i) : ℝ :=
  ∑ θ, oldLaw P i θ x * f (θ, z)

/-- `W_i(f) = Σ_{sᵢ} max_z Σ_θ μ̄ᵢ(θ, sᵢ) f(θ, z)`: the best value of the test `f` from the old
signal alone. -/
def sourceScore (P : Information Ω (Profile S)) (i : I) (f : Ω × (S i × T i) → ℝ) : ℝ :=
  ∑ x, univ.sup' univ_nonempty (rowScore P i f x)

/-- `E_{γ̄ᵢ} f`: the expected value of `f(θ, sᵢ, tᵢ)` under the coupling. -/
def pairScore {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)} (C : Coupling P Q)
    (i : I) (f : Ω × (S i × T i) → ℝ) : ℝ :=
  ∑ θ, ∑ z, pairLaw C i θ z * f (θ, z)

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] [∀ i, DecidableEq (T i)] in
theorem garbled_score_eq (P : Information Ω (Profile S)) (i : I) (h : S i → Law (S i × T i))
    (f : Ω × (S i × T i) → ℝ) :
    ∑ p : Ω × (S i × T i), garbled P i h p.1 p.2 * f p =
      ∑ x, ∑ z, h x z * rowScore P i f x z := by
  rw [Fintype.sum_prod_type]
  calc ∑ θ, ∑ z, garbled P i h θ z * f (θ, z)
        = ∑ θ, ∑ z, ∑ x, oldLaw P i θ x * h x z * f (θ, z) := by
          simp only [garbled, sum_mul]
    _ = ∑ z, ∑ θ, ∑ x, oldLaw P i θ x * h x z * f (θ, z) := sum_comm
    _ = ∑ z, ∑ x, ∑ θ, oldLaw P i θ x * h x z * f (θ, z) :=
          sum_congr rfl fun z _ ↦ sum_comm
    _ = ∑ x, ∑ z, ∑ θ, oldLaw P i θ x * h x z * f (θ, z) := sum_comm
    _ = _ := sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ by
          rw [rowScore, mul_sum]; exact sum_congr rfl fun θ _ ↦ by ring

omit [∀ i, DecidableEq (T i)] in
/-- A kernel can do no better than the best report at each old signal. -/
theorem garbled_score_le (P : Information Ω (Profile S)) (i : I) (h : S i → Law (S i × T i))
    (f : Ω × (S i × T i) → ℝ) :
    ∑ p : Ω × (S i × T i), garbled P i h p.1 p.2 * f p ≤ sourceScore P i f := by
  rw [garbled_score_eq, sourceScore]
  refine sum_le_sum fun x _ ↦ ?_
  have hone := (h x).sum_one
  unfold mass at hone
  calc ∑ z, h x z * rowScore P i f x z
        ≤ ∑ z, h x z * univ.sup' univ_nonempty (rowScore P i f x) :=
          sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ z))
            ((h x).nonneg z)
    _ = _ := by rw [← sum_mul, hone, one_mul]

omit [∀ i, DecidableEq (T i)] in
/-- A best report at every old signal. -/
theorem exists_best_report (P : Information Ω (Profile S)) (i : I) (f : Ω × (S i × T i) → ℝ) :
    ∃ zs : S i → S i × T i, ∀ x z, rowScore P i f x z ≤ rowScore P i f x (zs x) := by
  choose zs _ hz using fun x ↦ univ.exists_max_image (rowScore P i f x) univ_nonempty
  exact ⟨zs, fun x z ↦ hz x z (mem_univ z)⟩

omit [∀ i, DecidableEq (T i)] in
theorem sourceScore_eq (P : Information Ω (Profile S)) (i : I) (f : Ω × (S i × T i) → ℝ)
    (zs : S i → S i × T i) (hz : ∀ x z, rowScore P i f x z ≤ rowScore P i f x (zs x)) :
    sourceScore P i f = ∑ x, rowScore P i f x (zs x) :=
  sum_congr rfl fun x _ ↦ le_antisymm (sup'_le _ _ fun z _ ↦ hz x z) (le_sup' _ (mem_univ _))

/-- The deterministic kernel that sends each old signal to a best report attains `W_i(f)`. -/
theorem exists_garbled_score_eq (P : Information Ω (Profile S)) (i : I)
    (f : Ω × (S i × T i) → ℝ) :
    ∃ h : S i → Law (S i × T i),
      ∑ p : Ω × (S i × T i), garbled P i h p.1 p.2 * f p = sourceScore P i f := by
  obtain ⟨zs, hz⟩ := exists_best_report P i f
  refine ⟨fun x ↦ point (zs x), ?_⟩
  rw [garbled_score_eq, sourceScore_eq P i f zs hz]
  refine sum_congr rfl fun x _ ↦ ?_
  simp [point]

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
theorem pairScore_eq {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (i : I) (f : Ω × (S i × T i) → ℝ) :
    pairScore C i f = ∑ p : Ω × (S i × T i), pairLaw C i p.1 p.2 * f p := by
  rw [Fintype.sum_prod_type]; rfl

/-- `E_{γ̄ᵢ} f - W_i(f) ≤ TV(γ̄ᵢ, μ̄ᵢ hᵢ)` for every kernel `hᵢ` and test `f` in `[0, 1]`. -/
theorem score_sub_le_kernelError {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (i : I) (f : Ω × (S i × T i) → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1)
    (h : S i → Law (S i × T i)) :
    pairScore C i f - sourceScore P i f ≤ kernelError C i h := by
  have hmass : mass (fun p : Ω × (S i × T i) ↦ pairLaw C i p.1 p.2) =
      mass (fun p : Ω × (S i × T i) ↦ garbled P i h p.1 p.2) := by
    unfold mass
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun p ↦ garbled P i h p.1 p.2),
      mass_pairLaw, mass_garbled]
  have htv := test_bound _ _ f hmass (fun p ↦ (hf p).1) (fun p ↦ (hf p).2)
  have hle := garbled_score_le P i h f
  rw [pairScore_eq]
  unfold kernelError
  linarith

/-- `E_{γ̄ᵢ} f - W_i(f) ≤ D_i(γ)`: the "≥" half of the dual form of `D_i`. -/
theorem score_sub_le_decError {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (i : I) (f : Ω × (S i × T i) → ℝ) (hf : ∀ y, f y ∈ Set.Icc (0 : ℝ) 1) :
    pairScore C i f - sourceScore P i f ≤ decError C i :=
  le_ciInf fun h ↦ score_sub_le_kernelError C i f hf h

end Scores

/-! ### The minimax step: one weighted test certifies `η^dec` -/

section Certificate
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

/-- Raw parameters: a coupling array and one kernel array per player. -/
abbrev DecParams (Ω : Type) (S T : I → Type) :=
  (Ω → Profile S → Profile T → ℝ) × ((i : I) → S i → S i × T i → ℝ)

/-- Couplings of `P` and `Q` together with kernels `hᵢ : Sᵢ → Δ(Sᵢ × Tᵢ)`. -/
def paramSet : Set (DecParams Ω S T) :=
  {w | (∀ θ s t, 0 ≤ w.1 θ s t) ∧ (∀ θ s, ∑ t, w.1 θ s t = P.weight θ s) ∧
    (∀ θ t, ∑ s, w.1 θ s t = Q.weight θ t) ∧ ∀ i x, w.2 i x ∈ Duality.weightSimplex _}

/-- The residuals `γ̄ᵢ - μ̄ᵢ hᵢ`, one for each player. -/
def residual (w : DecParams Ω S T) : Duality.Residual (fun i : I ↦ Ω × (S i × T i)) :=
  fun i y ↦ (∑ s, ∑ t, if s i = y.2.1 ∧ t i = y.2.2 then w.1 y.1 s t else 0) -
    ∑ x, oldLaw P i y.1 x * w.2 i x y.2

variable {P Q}

/-- The coupling given by admissible parameters. -/
def paramCoupling {w : DecParams Ω S T} (hw : w ∈ paramSet P Q) : Coupling P Q where
  weight := w.1
  nonneg := hw.1
  left := hw.2.1
  right := hw.2.2.1

/-- The kernels given by admissible parameters. -/
def paramKernel {w : DecParams Ω S T} (hw : w ∈ paramSet P Q) (i : I) (x : S i) :
    Law (S i × T i) :=
  ⟨w.2 i x, (hw.2.2.2 i x).1, (hw.2.2.2 i x).2⟩

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)] in
/-- The parameters of a coupling and kernels. -/
theorem mem_paramSet (C : Coupling P Q) (h : (i : I) → S i → Law (S i × T i)) :
    ((C.weight, fun i x z ↦ h i x z) : DecParams Ω S T) ∈ paramSet P Q :=
  ⟨C.nonneg, C.left, C.right, fun i x ↦ ⟨(h i x).nonneg, (h i x).sum_one⟩⟩

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
theorem residual_eq {w : DecParams Ω S T} (hw : w ∈ paramSet P Q) (i : I)
    (y : Ω × (S i × T i)) :
    residual P w i y =
      pairLaw (paramCoupling hw) i y.1 y.2 - garbled P i (paramKernel hw i) y.1 y.2 := rfl

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
theorem tv_residual {w : DecParams Ω S T} (hw : w ∈ paramSet P Q) (i : I) :
    tv (residual P w i) 0 = kernelError (paramCoupling hw) i (paramKernel hw i) := by
  simp only [tv, Pi.zero_apply, sub_zero, kernelError, residual_eq hw]

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
theorem residual_test {w : DecParams Ω S T} (hw : w ∈ paramSet P Q) (i : I)
    (f : Ω × (S i × T i) → ℝ) :
    ∑ y, residual P w i y * f y = pairScore (paramCoupling hw) i f -
      ∑ p : Ω × (S i × T i), garbled P i (paramKernel hw i) p.1 p.2 * f p := by
  simp only [residual_eq hw, sub_mul, sum_sub_distrib, pairScore_eq]

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
theorem residual_sum_zero {w : DecParams Ω S T} (hw : w ∈ paramSet P Q) (i : I) :
    ∑ y, residual P w i y = 0 := by
  have := residual_test hw i (fun _ ↦ 1)
  simp only [mul_one] at this
  rw [this, pairScore_eq]
  simp only [mul_one]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun p ↦ garbled P i _ p.1 p.2),
    mass_pairLaw, mass_garbled, sub_self]

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
theorem residual_lin (a b : ℝ) (u v : DecParams Ω S T) :
    residual P (a • u + b • v) = a • residual P u + b • residual P v := by
  funext i y
  have hite (c : Prop) [Decidable c] (x z : ℝ) :
      (if c then a * x + b * z else 0) = a * (if c then x else 0) + b * (if c then z else 0) := by
    split_ifs <;> ring
  simp only [residual, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hite, mul_add, sum_add_distrib, ← mul_sum, mul_left_comm _ a,
    mul_left_comm _ b]
  ring

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] in
theorem residual_continuous : Continuous (residual (I := I) (S := S) (T := T) P) := by
  refine continuous_pi fun i ↦ continuous_pi fun y ↦ ?_
  refine Continuous.sub (continuous_finsetSum _ fun s _ ↦ continuous_finsetSum _ fun t _ ↦ ?_)
    (continuous_finsetSum _ fun x _ ↦ ?_)
  · by_cases hc : s i = y.2.1 ∧ t i = y.2.2
    · simp only [hc, and_self, ite_true]; fun_prop
    · simp only [hc, ite_false]; exact continuous_const
  · fun_prop

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)] in
theorem paramSet_convex : Convex ℝ (paramSet P Q) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun θ s t ↦ ?_, fun θ s ↦ ?_, fun θ t ↦ ?_, fun i x ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hu.1 θ s t)) (mul_nonneg hb (hv.1 θ s t))
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sum_add_distrib, ← mul_sum, hu.2.1, hv.2.1, ← add_mul, hab, one_mul]
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sum_add_distrib, ← mul_sum, hu.2.2.1, hv.2.2.1, ← add_mul, hab, one_mul]
  · exact Duality.convex_weightSimplex (hu.2.2.2 i x) (hv.2.2.2 i x) ha hb hab

omit [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)] in
theorem paramSet_compact : IsCompact (paramSet P Q) := by
  have hc1 : IsClosed {w : DecParams Ω S T | ∀ θ s t, 0 ≤ w.1 θ s t} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun θ ↦ isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
      isClosed_le continuous_const (by fun_prop)
  have hc2 : IsClosed {w : DecParams Ω S T | ∀ θ s, ∑ t, w.1 θ s t = P.weight θ s} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun θ ↦ isClosed_iInter fun s ↦
      isClosed_eq (by fun_prop) continuous_const
  have hc3 : IsClosed {w : DecParams Ω S T | ∀ θ t, ∑ s, w.1 θ s t = Q.weight θ t} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun θ ↦ isClosed_iInter fun t ↦
      isClosed_eq (by fun_prop) continuous_const
  have hc4 : IsClosed {w : DecParams Ω S T | ∀ i x, w.2 i x ∈ Duality.weightSimplex _} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun x ↦
      Duality.isCompact_weightSimplex.isClosed.preimage (by fun_prop)
  have hclosed : IsClosed (paramSet P Q) := hc1.inter (hc2.inter (hc3.inter hc4))
  refine (isCompact_Icc (a := (0 : DecParams Ω S T)) (b := 1)).of_isClosed_subset hclosed ?_
  intro w hw
  refine ⟨⟨fun θ s t ↦ hw.1 θ s t, fun i x z ↦ (hw.2.2.2 i x).1 z⟩,
    ⟨fun θ s t ↦ ?_, fun i x z ↦ ?_⟩⟩
  · calc w.1 θ s t ≤ ∑ t', w.1 θ s t' := single_le_sum (fun t' _ ↦ hw.1 θ s t') (mem_univ t)
      _ = P.weight θ s := hw.2.1 θ s
      _ ≤ ∑ s', P.weight θ s' := single_le_sum (fun s' _ ↦ P.nonneg θ s') (mem_univ s)
      _ ≤ ∑ θ', ∑ s', P.weight θ' s' :=
          single_le_sum (fun θ' _ ↦ sum_nonneg fun s' _ ↦ P.nonneg θ' s') (mem_univ θ)
      _ = 1 := P.total
  · calc w.2 i x z ≤ ∑ z', w.2 i x z' :=
          single_le_sum (fun z' _ ↦ (hw.2.2.2 i x).1 z') (mem_univ z)
      _ = 1 := (hw.2.2.2 i x).2

variable [Nonempty I]

omit [∀ i, Nonempty (S i)] [DecidableEq I] in
/-- A weighted average of the `D_i(γ)` is at most their maximum. -/
theorem weighted_le_max (p : Law I) (d : I → ℝ) :
    ∑ i, p i * d i ≤ univ.sup' univ_nonempty d := by
  have hone := p.sum_one
  unfold mass at hone
  calc ∑ i, p i * d i ≤ ∑ i, p i * univ.sup' univ_nonempty d :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_sup' d (mem_univ i)) (p.nonneg i)
    _ = _ := by rw [← sum_mul, hone, one_mul]

/-- **The minimax step for decision environments.** There are a coupling `C₀` and kernels `h₀`
that attain `η^dec`, and player weights `p` with tests `vᵢ : Θ × Sᵢ × Tᵢ → [0, 1]` such that
`Σᵢ pᵢ (E_{γ̄ᵢ} vᵢ - W_i(vᵢ)) ≥ η^dec` for every coupling `γ`. -/
theorem decision_certificate (hprior : P.prior = Q.prior) :
    ∃ (C₀ : Coupling P Q) (h₀ : (i : I) → S i → Law (S i × T i)) (p : Law I)
      (v : (i : I) → Ω × (S i × T i) → ℝ),
      (∀ i y, v i y ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, kernelError C₀ i (h₀ i) ≤ etaDec P Q) ∧
      ∀ C : Coupling P Q,
        etaDec P Q ≤ ∑ i, p i * (pairScore C i (v i) - sourceScore P i (v i)) := by
  classical
  have hC : Nonempty (Coupling P Q) :=
    ⟨independentCoupling P Q hprior (point fun i ↦ Classical.arbitrary (T i))⟩
  let C' := Classical.arbitrary (Coupling P Q)
  let K := residual P '' paramSet P Q
  have hne : K.Nonempty :=
    ⟨_, _, mem_paramSet C' (fun i _ ↦ point (Classical.arbitrary _)), rfl⟩
  have hconv : Convex ℝ K := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    exact ⟨a • u + b • v, paramSet_convex hu hv ha hb hab, residual_lin a b u v⟩
  have hcomp : IsCompact K := paramSet_compact.image (residual_continuous (P := P))
  have hzero : ∀ k ∈ K, ∀ i, ∑ x, k i x = 0 := by
    rintro _ ⟨w, hw, rfl⟩ i
    exact residual_sum_zero hw i
  obtain ⟨_, ⟨w₀, hw₀, rfl⟩, p, v, hv, hcert⟩ :=
    Duality.common_test_certificate K hne hconv hcomp hzero
  set M := Duality.maxTV (residual P w₀)
  -- every coupling scores at least `M` against the common test
  have hlow (C : Coupling P Q) :
      M ≤ ∑ i, p i * (pairScore C i (v i) - sourceScore P i (v i)) := by
    choose hs hhs using fun i ↦ exists_garbled_score_eq P i (v i)
    have hw := mem_paramSet C hs
    have h1 := (hcert _ ⟨_, hw, rfl⟩).1
    refine h1.trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
    rw [residual_test hw i (v i)]
    exact congrArg _ (by rw [← hhs i]; rfl)
  have hM_le : M ≤ etaDec P Q := by
    refine le_ciInf fun C ↦ (hlow C).trans ?_
    exact (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (score_sub_le_decError C i (v i) (hv i)) (p.nonneg i)).trans (weighted_le_max p _)
  have hle_M : ∀ i, kernelError (paramCoupling hw₀) i (paramKernel hw₀ i) ≤ M := fun i ↦
    (tv_residual hw₀ i).symm.le.trans (le_sup' (fun j ↦ tv (residual P w₀ j) 0) (mem_univ i))
  have hη_le : etaDec P Q ≤ M := (etaDec_le (paramCoupling hw₀)).trans
    (sup'_le _ _ fun i _ ↦ (decError_le _ i _).trans (hle_M i))
  have hEq : etaDec P Q = M := le_antisymm hη_le hM_le
  exact ⟨paramCoupling hw₀, paramKernel hw₀, p, v, hv, fun i ↦ hEq ▸ hle_M i,
    fun C ↦ hEq ▸ hlow C⟩

end Certificate

/-! ### One player: the dual form of `D_i(γ)` and part (a) -/

section OnePlayer
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}

/-- **The dual form of `D_i(γ)`, with attainment.** Some kernel attains the minimum in
`D_i(γ) = min_h TV(γ̄ᵢ, μ̄ᵢ h)`, and some test `f : Θ × Sᵢ × Tᵢ → [0, 1]` attains
`D_i(γ) = max_f (E_{γ̄ᵢ} f - W_i(f))` (equation `eq:dual-D`). -/
theorem decError_dual (C : Coupling P Q) (i : I) :
    ∃ (h₀ : S i → Law (S i × T i)) (f : Ω × (S i × T i) → ℝ),
      (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) ∧ kernelError C i h₀ = decError C i ∧
      pairScore C i f - sourceScore P i f = decError C i := by
  classical
  let kset : Set (S i → S i × T i → ℝ) := {k | ∀ x, k x ∈ Duality.weightSimplex _}
  let L : (S i → S i × T i → ℝ) → Duality.Residual (fun _ : Unit ↦ Ω × (S i × T i)) :=
    fun k _ y ↦ pairLaw C i y.1 y.2 - ∑ x, oldLaw P i y.1 x * k x y.2
  let toLaw : ∀ k ∈ kset, S i → Law (S i × T i) := fun k hk x ↦ ⟨k x, (hk x).1, (hk x).2⟩
  have hL (k) (hk : k ∈ kset) (y : Ω × (S i × T i)) :
      L k () y = pairLaw C i y.1 y.2 - garbled P i (toLaw k hk) y.1 y.2 := rfl
  have hkset_compact : IsCompact kset := by
    have hc : IsClosed kset := by
      simp only [kset, Set.ofPred_forall]
      exact isClosed_iInter fun x ↦
        Duality.isCompact_weightSimplex.isClosed.preimage (by fun_prop)
    refine (isCompact_Icc (a := (0 : S i → S i × T i → ℝ)) (b := 1)).of_isClosed_subset hc ?_
    intro k hk
    exact ⟨fun x z ↦ (hk x).1 z, fun x z ↦ (single_le_sum (fun z' _ ↦ (hk x).1 z')
      (mem_univ z)).trans (hk x).2.le⟩
  have hL_cont : Continuous L := by
    refine continuous_pi fun _ ↦ continuous_pi fun y ↦ ?_
    exact continuous_const.sub (continuous_finsetSum _ fun x _ ↦ by fun_prop)
  let K := L '' kset
  have hne : K.Nonempty := ⟨_, fun _ ↦ (point (Classical.arbitrary (S i × T i))).weight,
    fun _ ↦ ⟨(point _).nonneg, (point _).sum_one⟩, rfl⟩
  have hconv : Convex ℝ K := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    refine ⟨a • u + b • v, fun x ↦ Duality.convex_weightSimplex (hu x) (hv x) ha hb hab, ?_⟩
    funext _ y
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sub,
      ← mul_sum, mul_left_comm _ a, mul_left_comm _ b]
    have : pairLaw C i y.1 y.2 = (a + b) * pairLaw C i y.1 y.2 := by rw [hab, one_mul]
    linarith
  have hzero : ∀ k ∈ K, ∀ u, ∑ y, k u y = 0 := by
    rintro _ ⟨k, hk, rfl⟩ _
    simp only [hL k hk, sum_sub_distrib]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun p ↦ garbled P i _ p.1 p.2),
      mass_pairLaw, mass_garbled, sub_self]
  obtain ⟨_, ⟨k₀, hk₀, rfl⟩, p, v, hv, hcert⟩ :=
    Duality.common_test_certificate K hne hconv (hkset_compact.image hL_cont) hzero
  have hp : p () = 1 := by have := p.sum_one; simpa [mass] using this
  have hmax (k) (hk : k ∈ kset) : Duality.maxTV (L k) = kernelError C i (toLaw k hk) := by
    simp only [Duality.maxTV, univ_unique, sup'_singleton, tv, Pi.zero_apply, sub_zero,
      kernelError, hL k hk]
  obtain ⟨hs, hhs⟩ := exists_garbled_score_eq P i (v ())
  have hsk : (fun x ↦ (hs x).weight) ∈ kset := fun x ↦ ⟨(hs x).nonneg, (hs x).sum_one⟩
  have h1 := (hcert _ ⟨_, hsk, rfl⟩).1
  rw [hmax k₀ hk₀] at h1
  simp only [univ_unique, sum_singleton, hp, one_mul, PUnit.default_eq_unit] at h1
  have hval : ∑ y, L (fun x ↦ (hs x).weight) () y * v () y =
      pairScore C i (v ()) - sourceScore P i (v ()) := by
    rw [← hhs, pairScore_eq, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sub_mul]; rfl
  rw [hval] at h1
  have h2 := score_sub_le_decError C i (v ()) (hv ())
  have h3 := decError_le C i (toLaw k₀ hk₀)
  exact ⟨toLaw k₀ hk₀, v (), hv (), le_antisymm (h1.trans h2) h3,
    le_antisymm h2 (h3.trans h1)⟩

/-- The value of the new signal to a player who keeps the old one, in the decision problem
`v : Θ × B → [0, 1]`:
`Σ_{sᵢ,tᵢ} max_b Σ_θ γ̄ᵢ(θ, sᵢ, tᵢ) v(θ, b) - Σ_{sᵢ} max_b Σ_θ μ̄ᵢ(θ, sᵢ) v(θ, b)`. -/
def infoValue (C : Coupling P Q) (i : I) {B : Type} [Fintype B] [Nonempty B] (v : Ω → B → ℝ) :
    ℝ :=
  ∑ z : S i × T i, univ.sup' univ_nonempty (fun b ↦ ∑ θ, pairLaw C i θ z * v θ b) -
    ∑ x : S i, univ.sup' univ_nonempty (fun b ↦ ∑ θ, oldLaw P i θ x * v θ b)

/-- No decision problem values the new signal by more than `D_i(γ)`. -/
theorem infoValue_le_decError (C : Coupling P Q) (i : I) {B : Type} [Fintype B] [Nonempty B]
    (v : Ω → B → ℝ) (hv : ∀ θ b, v θ b ∈ Set.Icc (0 : ℝ) 1) :
    infoValue C i v ≤ decError C i := by
  refine le_ciInf fun h ↦ ?_
  choose d _ hd using fun z : S i × T i ↦
    univ.exists_max_image (fun b ↦ ∑ θ, pairLaw C i θ z * v θ b) univ_nonempty
  let F : Ω × (S i × T i) → ℝ := fun p ↦ v p.1 (d p.2)
  have hfirst : ∑ z : S i × T i, univ.sup' univ_nonempty (fun b ↦ ∑ θ, pairLaw C i θ z * v θ b)
      = ∑ p : Ω × (S i × T i), pairLaw C i p.1 p.2 * F p := by
    conv_rhs => rw [Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun z _ ↦ le_antisymm (sup'_le _ _ fun b _ ↦ hd z b (mem_univ b))
      (le_sup' (fun b ↦ ∑ θ, pairLaw C i θ z * v θ b) (mem_univ (d z)))
  have hsecond : ∑ p : Ω × (S i × T i), garbled P i h p.1 p.2 * F p ≤
      ∑ x : S i, univ.sup' univ_nonempty (fun b ↦ ∑ θ, oldLaw P i θ x * v θ b) := by
    rw [garbled_score_eq]
    refine sum_le_sum fun x _ ↦ ?_
    have hone := (h x).sum_one
    unfold mass at hone
    calc ∑ z, h x z * rowScore P i F x z
          ≤ ∑ z, h x z * univ.sup' univ_nonempty (fun b ↦ ∑ θ, oldLaw P i θ x * v θ b) :=
            sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
              (le_sup' (fun b ↦ ∑ θ, oldLaw P i θ x * v θ b) (mem_univ (d z))) ((h x).nonneg z)
      _ = _ := by rw [← sum_mul, hone, one_mul]
  have hmass : mass (fun p : Ω × (S i × T i) ↦ pairLaw C i p.1 p.2) =
      mass (fun p : Ω × (S i × T i) ↦ garbled P i h p.1 p.2) := by
    unfold mass
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun p ↦ garbled P i h p.1 p.2),
      mass_pairLaw, mass_garbled]
  have htv := test_bound _ _ F hmass (fun p ↦ (hv _ _).1) (fun p ↦ (hv _ _).2)
  unfold infoValue kernelError
  rw [hfirst]
  linarith

/-- **Part (a) of the decision theorem.** `D_i(γ)` is the largest value of the new signal to a
player who keeps the old one, over decision problems `v : Θ × B → [0, 1]` with `B` finite; the
maximum is attained with `B = Sᵢ × Tᵢ`. -/
theorem decError_isGreatest (C : Coupling P Q) (i : I) :
    IsGreatest {r | ∃ (B : Type) (hF : Fintype B) (hN : Nonempty B) (v : Ω → B → ℝ),
      (∀ θ b, v θ b ∈ Set.Icc (0 : ℝ) 1) ∧ (letI := hF; letI := hN; infoValue C i v) = r}
      (decError C i) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, f, hf, -, hval⟩ := decError_dual C i
    refine ⟨S i × T i, inferInstance, inferInstance, fun θ z ↦ f (θ, z), fun θ z ↦ hf _,
      le_antisymm (infoValue_le_decError C i _ fun θ z ↦ hf _) ?_⟩
    rw [← hval]
    unfold infoValue
    refine sub_le_sub ?_ le_rfl
    rw [pairScore, sum_comm]
    exact sum_le_sum fun z _ ↦ le_sup' (fun b ↦ ∑ θ, pairLaw C i θ z * f (θ, b)) (mem_univ z)
  · rintro _ ⟨B, hF, hN, v, hv, rfl⟩
    exact infoValue_le_decError C i v hv

end OnePlayer

end Decision
end PrivateForecast
end
