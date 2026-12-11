module

public import PrivateForecast.Defs
public import Mathlib.Topology.Sion

/-!
# Existence of a Bayes correlated equilibrium

Every finite game has an obedient rule under every finite information structure: there is a
recommendation rule `ρ(a ∣ θ, t)` against which no player gains from any deviation that
depends on its own signal and its own recommendation.

The upper bound of the approximate-reproduction theorem (`PrivateForecast.Approx`) mixes an
optimal exact reproduction with such a rule. The proof follows the minimax argument of
Hart and Schmeidler (1989) and uses Mathlib's Sion theorem (`Sion.exists_isSaddlePointOn`):

* `exists_stationary`: every nonnegative matrix `y` has a probability vector `p` with
  `∑_c p(c) y(c, b) = p(b) ∑_c y(b, c)` (a stationary law of the associated rate matrix);
* `product_balance`: a product of such laws makes every player's weighted deviation gain
  vanish identically;
* `exists_obedient`: the saddle point of the bilinear pairing between rules and bounded
  deviation weights is an obedient rule.

No fixed-point theorem is used.
-/

@[expose] public section

open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
namespace BCE
open QIS

/-- A bilinear form of Sion's theorem: an affine-affine continuous pairing on compact convex
nonempty sets has a saddle point. -/
theorem affine_saddle {E F : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (X : Set E) (Y : Set F) (f : E → F → ℝ)
    (neX : X.Nonempty) (cX : Convex ℝ X) (kX : IsCompact X)
    (neY : Y.Nonempty) (cY : Convex ℝ Y) (kY : IsCompact Y)
    (contL : ∀ y, Continuous fun x ↦ f x y) (contR : ∀ x, Continuous fun y ↦ f x y)
    (affL : ∀ y x x' (a b : ℝ), a + b = 1 → f (a • x + b • x') y = a * f x y + b * f x' y)
    (affR : ∀ x y y' (a b : ℝ), a + b = 1 → f x (a • y + b • y') = a * f x y + b * f x y') :
    ∃ x₀ ∈ X, ∃ y₀ ∈ Y, ∀ x ∈ X, ∀ y ∈ Y, f x₀ y ≤ f x y₀ := by
  have hcvx (y : F) : ConvexOn ℝ X (fun x ↦ f x y) :=
    ⟨cX, fun u _ v _ a b _ _ hab ↦ (affL y u v a b hab).le⟩
  have hccv (x : E) : ConcaveOn ℝ Y (fun y ↦ f x y) :=
    ⟨cY, fun u _ v _ a b _ _ hab ↦ (affR x u v a b hab).ge⟩
  obtain ⟨a, ha, b, hb, h⟩ := Sion.exists_isSaddlePointOn (f := f) neX cX kX
    (fun y _ ↦ (contL y).continuousOn.lowerSemicontinuousOn)
    (fun y _ ↦ (hcvx y).quasiconvexOn) cY neY kY
    (fun x _ ↦ (contR x).continuousOn.upperSemicontinuousOn)
    (fun x _ ↦ (hccv x).quasiconcaveOn)
  exact ⟨a, ha, b, hb, fun x hx y hy ↦ h x hx y hy⟩

/-! ## Stationary laws -/

section Stationary
variable {B : Type} [Fintype B] [DecidableEq B]

/-- The balance defect `∑_c p(c) y(c, b) - p(b) ∑_c y(b, c)`. -/
def balance (y : B → B → ℝ) (p : B → ℝ) (b : B) : ℝ :=
  ∑ c, p c * y c b - p b * ∑ c, y b c

omit [DecidableEq B] in
theorem sum_balance (y : B → B → ℝ) (p : B → ℝ) : ∑ b, balance y p b = 0 := by
  unfold balance
  rw [sum_sub_distrib, sum_comm]
  simp only [← mul_sum, sub_self]

private def pointVec (b : B) : B → ℝ := fun c ↦ if b = c then 1 else 0

private theorem pointVec_mem (b : B) : pointVec b ∈ Duality.weightSimplex B := by
  refine ⟨fun c ↦ ?_, by simp [pointVec]⟩
  unfold pointVec; split_ifs <;> norm_num

/-- Every nonnegative rate matrix on a finite nonempty set has a stationary probability law. -/
theorem exists_stationary [Nonempty B] (y : B → B → ℝ) (hy : ∀ b c, 0 ≤ y b c) :
    ∃ p : Law B, ∀ b, ∑ c, p c * y c b = p b * ∑ c, y b c := by
  let X := Duality.weightSimplex B
  let f : (B → ℝ) → (B → ℝ) → ℝ := fun p q ↦ ∑ b, q b * balance y p b
  obtain ⟨p₀, hp₀, q₀, hq₀, hs⟩ := affine_saddle X X f
    ⟨_, pointVec_mem (Classical.arbitrary B)⟩ Duality.convex_weightSimplex
    Duality.isCompact_weightSimplex
    ⟨_, pointVec_mem (Classical.arbitrary B)⟩ Duality.convex_weightSimplex
    Duality.isCompact_weightSimplex
    (fun q ↦ by unfold f balance; fun_prop) (fun p ↦ by unfold f; fun_prop)
    (fun q p p' a b _ ↦ by
      have hlin : ∀ c, balance y (a • p + b • p') c = a * balance y p c + b * balance y p' c := by
        intro c
        simp only [balance, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
          mul_assoc, ← mul_sum]
        ring
      simp only [f, hlin, mul_add, sum_add_distrib]
      rw [mul_sum, mul_sum]
      congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring)
    (fun p q q' a b hab ↦ by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum,
        mul_assoc])
  -- For every `q` in the simplex, `f p₀ q ≤ 0`.
  have hle : ∀ q ∈ X, f p₀ q ≤ 0 := by
    intro q hq
    obtain ⟨b₀, _, hb₀⟩ := univ.exists_max_image q₀ univ_nonempty
    refine (hs _ (pointVec_mem b₀) q hq).trans ?_
    have e : f (pointVec b₀) q₀ = ∑ b, y b₀ b * (q₀ b - q₀ b₀) := by
      simp only [f, balance, pointVec, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
        ite_true, mul_sub, sum_sub_distrib]
      congr 1
      · exact sum_congr rfl fun b _ ↦ mul_comm _ _
      · rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
        simp only [ite_true, mul_sum]
        exact sum_congr rfl fun b _ ↦ mul_comm _ _
    rw [e]
    exact sum_nonpos fun b _ ↦ mul_nonpos_of_nonneg_of_nonpos (hy b₀ b)
      (sub_nonpos.mpr (hb₀ b (mem_univ b)))
  have hpt : ∀ b, balance y p₀ b ≤ 0 := by
    intro b
    have := hle _ (pointVec_mem b)
    simpa [f, pointVec] using this
  have hz : ∀ b, balance y p₀ b = 0 := fun b ↦
    (sum_eq_zero_iff_of_nonpos (fun b _ ↦ hpt b)).mp (sum_balance y p₀) b (mem_univ b)
  refine ⟨⟨p₀, hp₀.1, hp₀.2⟩, fun b ↦ ?_⟩
  have := hz b
  unfold balance at this
  change ∑ c, p₀ c * y c b = p₀ b * ∑ c, y b c
  linarith

end Stationary

/-! ## Product laws balance every weighted deviation -/

section Product
variable {I : Type} [Fintype I] [DecidableEq I] {Act : I → Type} [∀ i, Fintype (Act i)]
  [∀ i, DecidableEq (Act i)]

/-- The involution `(a, b) ↦ (a[i ↦ b], a i)`. -/
def swapAt (i : I) : Profile Act × Act i → Profile Act × Act i :=
  fun x ↦ (Function.update x.1 i x.2, x.1 i)

theorem swapAt_involutive (i : I) : Function.Involutive (swapAt (Act := Act) i) := by
  rintro ⟨a, b⟩
  simp [swapAt]

theorem prod_update_erase (q : (j : I) → Law (Act j)) (i : I) (a : Profile Act) (b : Act i) :
    ∏ j ∈ univ.erase i, q j (Function.update a i b j) = ∏ j ∈ univ.erase i, q j (a j) :=
  prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- A product of laws whose `i`-th factor is stationary for `Y` makes the weighted deviation
gain of player `i` vanish, whatever the payoff `U`. -/
theorem product_balance (q : (j : I) → Law (Act j)) (i : I) (Y : Act i → Act i → ℝ)
    (hq : ∀ b, ∑ c, q i c * Y c b = q i b * ∑ c, Y b c) (U : Profile Act → ℝ) :
    ∑ a, (∏ j, q j (a j)) * ∑ b, Y (a i) b * (U (Function.update a i b) - U a) = 0 := by
  set ρ : Profile Act → ℝ := fun a ↦ ∏ j ∈ univ.erase i, q j (a j)
  have hsplit (a : Profile Act) : ∏ j, q j (a j) = q i (a i) * ρ a :=
    (mul_prod_erase univ (fun j ↦ q j (a j)) (mem_univ i)).symm
  have hρ (a : Profile Act) (b : Act i) : ρ (Function.update a i b) = ρ a :=
    prod_update_erase q i a b
  -- first term, reindexed by the involution
  have h1 : ∑ a, ∑ b, q i (a i) * ρ a * Y (a i) b * U (Function.update a i b) =
      ∑ a, ∑ c, q i c * ρ a * Y c (a i) * U a := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (swapAt_involutive i).toPerm _ _ fun x ↦ ?_
    obtain ⟨a, b⟩ := x
    simp [swapAt, hρ]
  have h2 : ∑ a, ∑ c, q i c * ρ a * Y c (a i) * U a =
      ∑ a, q i (a i) * ρ a * (∑ b, Y (a i) b) * U a := by
    refine sum_congr rfl fun a _ ↦ ?_
    have := hq (a i)
    calc ∑ c, q i c * ρ a * Y c (a i) * U a = (∑ c, q i c * Y c (a i)) * ρ a * U a := by
          rw [sum_mul, sum_mul]; exact sum_congr rfl fun c _ ↦ by ring
      _ = _ := by rw [this]; ring
  calc ∑ a, (∏ j, q j (a j)) * ∑ b, Y (a i) b * (U (Function.update a i b) - U a)
      = ∑ a, ∑ b, q i (a i) * ρ a * Y (a i) b * U (Function.update a i b) -
          ∑ a, q i (a i) * ρ a * (∑ b, Y (a i) b) * U a := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [hsplit, mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun b _ ↦ by ring
    _ = 0 := by rw [h1, h2, sub_self]

end Product

/-! ## Existence of an obedient rule -/

section Existence
variable {I Ω T : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype T]
  {New Act : I → Type} [∀ i, Fintype (New i)] [∀ i, DecidableEq (New i)]
  [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)] [∀ i, Nonempty (Act i)]

/-- Deviation weights: `y i z c b` is the weight of the switch `c ↦ b` of player `i` at own
signal `z`. -/
abbrev Weights (New Act : I → Type) := (i : I) → New i → Act i → Act i → ℝ

/-- The coefficient of the rule entry `w(θ, t, a)` in the pairing. -/
def kern (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (y : Weights New Act) (ω : Ω) (t : T) (a : Profile Act) : ℝ :=
  Q.weight ω t * ∑ i, ∑ b, y i (n i t) (a i) b *
    (G.utility i ω (Function.update a i b) - G.utility i ω a)

/-- The bilinear pairing between rule arrays and deviation weights. -/
def pairing (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (w : Ω → T → Profile Act → ℝ) (y : Weights New Act) : ℝ :=
  ∑ ω, ∑ t, ∑ a, w ω t a * kern G n Q y ω t a

theorem kern_affine (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (y y' : Weights New Act) (a b : ℝ) (ω : Ω) (t : T) (x : Profile Act) :
    kern G n Q (a • y + b • y') ω t x = a * kern G n Q y ω t x + b * kern G n Q y' ω t x := by
  simp only [kern, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum]
  ring

theorem pairing_affine_left (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (y : Weights New Act) (w w' : Ω → T → Profile Act → ℝ) (a b : ℝ) :
    pairing G n Q (a • w + b • w') y = a * pairing G n Q w y + b * pairing G n Q w' y := by
  simp only [pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
    mul_assoc, ← mul_sum]

theorem pairing_affine_right (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (w : Ω → T → Profile Act → ℝ) (y y' : Weights New Act) (a b : ℝ) :
    pairing G n Q w (a • y + b • y') = a * pairing G n Q w y + b * pairing G n Q w y' := by
  simp only [pairing, kern_affine, mul_add, sum_add_distrib, mul_left_comm _ a,
    mul_left_comm _ b, ← mul_sum]

theorem pairing_continuous_left (G : Game I Ω Act) (n : (i : I) → T → New i)
    (Q : Information Ω T) (y : Weights New Act) : Continuous fun w ↦ pairing G n Q w y := by
  unfold pairing; fun_prop

theorem pairing_continuous_right (G : Game I Ω Act) (n : (i : I) → T → New i)
    (Q : Information Ω T) (w : Ω → T → Profile Act → ℝ) : Continuous (pairing G n Q w) := by
  unfold pairing kern; fun_prop

private def rules (Ω T A : Type) [Fintype A] : Set (Ω → T → A → ℝ) :=
  {w | ∀ ω t, w ω t ∈ Duality.weightSimplex A}

private theorem rules_compact (Ω T A : Type) [Fintype Ω] [Fintype T] [Fintype A] :
    IsCompact (rules Ω T A) := by
  simpa [rules, Set.pi] using isCompact_univ_pi (fun _ : Ω ↦
    isCompact_univ_pi (fun _ : T ↦ Duality.isCompact_weightSimplex (I := A)))

private theorem rules_convex (Ω T A : Type) [Fintype A] : Convex ℝ (rules Ω T A) :=
  fun _ hu _ hv _ _ ha hb hab ω t ↦ Duality.convex_weightSimplex (hu ω t) (hv ω t) ha hb hab

/-- The gain of a deterministic deviation is the pairing with its indicator weights. -/
theorem gain_eq_pairing (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T)
    (ρ : Ω → T → Law (Profile Act)) (i : I) (d : New i → Act i → Act i) :
    G.deviate n Q ρ i d - G.follow Q ρ i =
      pairing G n Q (fun ω t a ↦ ρ ω t a)
        (Function.update 0 i (fun z c b ↦ if d z c = b then 1 else 0)) := by
  have hk (ω : Ω) (t : T) (a : Profile Act) :
      kern G n Q (Function.update 0 i (fun z c b ↦ if d z c = b then 1 else 0)) ω t a =
        Q.weight ω t * (G.utility i ω (Function.update a i (d (n i t) (a i))) -
          G.utility i ω a) := by
    unfold kern
    rw [Finset.sum_eq_single i]
    · simp only [Function.update_self, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
        ite_true]
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  simp only [pairing, hk, Game.deviate, Game.follow, payoff, Rows.expected, ← sum_sub_distrib,
    mul_sum]
  refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun t _ ↦ sum_congr rfl fun a _ ↦ by ring

omit [Fintype I] [DecidableEq I] in
theorem sum_mul_mul_sum_comm {α : Type} [Fintype α] (c : ℝ) (x : α → ℝ) (F : I → α → ℝ)
    [Fintype I] : ∑ a, x a * (c * ∑ i, F i a) = c * ∑ i, ∑ a, x a * F i a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- **Existence of a Bayes correlated equilibrium.** For every finite game, information
structure and observation maps, some rule makes every deviation unprofitable. -/
theorem exists_obedient (G : Game I Ω Act) (n : (i : I) → T → New i) (Q : Information Ω T) :
    ∃ ρ : Ω → T → Law (Profile Act), ∀ i d, G.deviate n Q ρ i d - G.follow Q ρ i ≤ 0 := by
  classical
  let X := rules Ω T (Profile Act)
  let Y : Set (Weights New Act) := Set.Icc 0 1
  let a₀ : Profile Act := fun i ↦ Classical.arbitrary (Act i)
  have hX : (fun (_ : Ω) (_ : T) (a : Profile Act) ↦ if a₀ = a then (1 : ℝ) else 0) ∈ X :=
    fun _ _ ↦ ⟨fun a ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩
  obtain ⟨w₀, hw₀, y₀, hy₀, hs⟩ := affine_saddle X Y (pairing G n Q) ⟨_, hX⟩
    (rules_convex _ _ _) (rules_compact _ _ _) ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (convex_Icc 0 1)
    isCompact_Icc (pairing_continuous_left G n Q) (pairing_continuous_right G n Q)
    (fun y w w' a b _ ↦ pairing_affine_left G n Q y w w' a b)
    (fun w y y' a b _ ↦ pairing_affine_right G n Q w y y' a b)
  -- stationary laws for `y₀`
  have hstat (i : I) (z : New i) : ∃ p : Law (Act i), ∀ b, ∑ c, p c * y₀ i z c b =
      p b * ∑ c, y₀ i z b c := exists_stationary _ (fun b c ↦ hy₀.1 i z b c)
  choose p hp using hstat
  let x : Ω → T → Profile Act → ℝ := fun _ t a ↦ ∏ j, p j (n j t) (a j)
  have hxX : x ∈ X := by
    intro ω t
    refine ⟨fun a ↦ prod_nonneg fun j _ ↦ (p j _).nonneg _, ?_⟩
    change ∑ a : Profile Act, ∏ j, p j (n j t) (a j) = 1
    rw [← Fintype.prod_sum (fun j c ↦ p j (n j t) c)]
    exact prod_eq_one fun j _ ↦ (p j (n j t)).sum_one
  have hx0 : pairing G n Q x y₀ = 0 := by
    unfold pairing
    refine sum_eq_zero fun ω _ ↦ sum_eq_zero fun t _ ↦ ?_
    simp only [kern]
    rw [sum_mul_mul_sum_comm, mul_eq_zero]
    right
    exact sum_eq_zero fun i _ ↦ product_balance (fun j ↦ p j (n j t)) i (y₀ i (n i t))
      (hp i (n i t)) (G.utility i ω)
  refine ⟨fun ω t ↦ ⟨w₀ ω t, (hw₀ ω t).1, (hw₀ ω t).2⟩, fun i d ↦ ?_⟩
  rw [gain_eq_pairing]
  refine (hs x hxX _ ⟨fun j z c b ↦ ?_, fun j z c b ↦ ?_⟩).trans hx0.le
  · by_cases h : j = i
    · subst h; simp only [Function.update_self]; split_ifs <;> norm_num
    · simp [Function.update_of_ne h]
  · by_cases h : j = i
    · subst h; simp only [Function.update_self]; split_ifs <;> norm_num
    · simp [Function.update_of_ne h]

end Existence
end BCE
end PrivateForecast
end
