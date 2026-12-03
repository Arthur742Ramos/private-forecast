module

public import PrivateForecast.Hoeffding

/-!
# A universal Brier contract (Proposition 5.2)

We formalize the universal Brier contract of Proposition 5.2 of *Private forecasts across
independent markets*.

Fix an accuracy `α ∈ (1/2, 1)` and put `κ = (2α - 1)² / 4`, `ℓ* = α (1 - α)` and
`ζ_n = √(log (n² / κ) / (2 n))`. In the `n`-market game a player reports
`q ∈ {1 - α, 1/2, α}ⁿ` and, in state `θ ∈ {0,1}ⁿ`, is paid
`U_n(q, θ) = (1/n)(1 - ℓ(q, θ)) + (1 - 1/n) 1{ℓ(q, θ) ≤ ℓ* - ζ_n}` where
`ℓ(q, θ) = (1/n) ∑ₖ (qᵏ - θᵏ)²` is the average Brier loss.

* `payment_nonneg`, `payment_le_one`: the payments lie in `[0, 1]`.
* `truthful_strict_margin`: Proposition 5.2(i); conditional on the own signal vector `s`, the
  posterior report `posterior s` beats every other report by at least `κ / n³` in expectation.
* `truthful_optimal`, `truthful_unique`, `isOptimal_iff`: the posterior report is the unique
  optimal report.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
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

/-- Numerical value of a grid point. -/
def Grid.val (α : ℝ) : Grid → ℝ
  | .low => 1 - α
  | .mid => 1 / 2
  | .high => α

/-- The state `θᵏ ∈ {0,1}` as a real number. -/
def bval (b : Bool) : ℝ := if b then 1 else 0

/-- `κ = (2α - 1)² / 4`. -/
def kappa (α : ℝ) : ℝ := (2 * α - 1) ^ 2 / 4

/-- `ℓ* = α (1 - α)`, the expected Brier loss of the posterior report in one market. -/
def lstar (α : ℝ) : ℝ := α * (1 - α)

/-- `ζ_n = √(log (n² / κ) / (2 n))`. -/
def zeta (α : ℝ) (n : ℕ) : ℝ := Real.sqrt (Real.log ((n : ℝ) ^ 2 / kappa α) / (2 * n))

/-- Average Brier loss `ℓ(q, θ) = (1/n) ∑ₖ (qᵏ - θᵏ)²`. -/
def loss (α : ℝ) {n : ℕ} (q : Fin n → Grid) (θ : Fin n → Bool) : ℝ :=
  (1 / n : ℝ) * ∑ k, ((q k).val α - bval (θ k)) ^ 2

/-- The universal Brier contract
`U_n(q, θ) = (1/n)(1 - ℓ(q, θ)) + (1 - 1/n) 1{ℓ(q, θ) ≤ ℓ* - ζ_n}`. -/
def payment (α : ℝ) {n : ℕ} (q : Fin n → Grid) (θ : Fin n → Bool) : ℝ :=
  (1 / n : ℝ) * (1 - loss α q θ) +
    (1 - 1 / n : ℝ) * (if loss α q θ ≤ lstar α - zeta α n then 1 else 0)

/-- Conditional law of one state given the own signal: `Pr(θᵏ = sᵏ) = α`. -/
def cw (α : ℝ) {n : ℕ} (s : Fin n → Bool) (k : Fin n) (y : Bool) : ℝ :=
  if y = s k then α else 1 - α

/-- Conditional weight `w_s(θ) = ∏ₖ (if θᵏ = sᵏ then α else 1 - α)` of a state vector given
the own signal vector `s` (binary forecasting structure with accuracy `α`). -/
def weight (α : ℝ) {n : ℕ} (s : Fin n → Bool) (θ : Fin n → Bool) : ℝ :=
  ∏ k, cw α s k (θ k)

/-- The posterior report `p(s)`: `α` where `sᵏ = 1` and `1 - α` where `sᵏ = 0`. -/
def posterior {n : ℕ} (s : Fin n → Bool) : Fin n → Grid :=
  fun k ↦ if s k then .high else .low

/-- Conditional expected payment `∑_θ w_s(θ) U_n(q, θ)`. -/
def expectedPayment (α : ℝ) {n : ℕ} (s : Fin n → Bool) (q : Fin n → Grid) : ℝ :=
  ∑ θ, weight α s θ * payment α q θ

/-! ### Elementary bounds -/

section Bounds
variable {α : ℝ}

lemma Grid.val_mem (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (v : Grid) : v.val α ∈ Set.Icc (0 : ℝ) 1 := by
  cases v <;> simp only [Grid.val, Set.mem_Icc] <;> constructor <;> linarith

lemma term_mem (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (v : Grid) (b : Bool) :
    (v.val α - bval b) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := Grid.val_mem hα0 hα1 v
  cases b <;> simp only [bval, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;> constructor <;>
    nlinarith

lemma loss_nonneg (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ} (q : Fin n → Grid)
    (θ : Fin n → Bool) : 0 ≤ loss α q θ := by
  unfold loss
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ (term_mem hα0 hα1 (q k) (θ k)).1)

lemma loss_le_one (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ} (q : Fin n → Grid)
    (θ : Fin n → Bool) : loss α q θ ≤ 1 := by
  unfold loss
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : ∑ k, ((q k).val α - bval (θ k)) ^ 2 ≤ n := by
    calc _ ≤ ∑ _k : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ (term_mem hα0 hα1 (q k) (θ k)).2
      _ = n := by simp
  rw [one_div, inv_mul_le_iff₀ hn', mul_one]
  exact this

/-- Payment bounds: `U_n(q, θ) ≥ 0` for `n ≥ 1` (here only `0 ≤ α ≤ 1` is used). -/
theorem payment_nonneg (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (q : Fin n → Grid) (θ : Fin n → Bool) : 0 ≤ payment α q θ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
  unfold payment
  have := loss_le_one hα0 hα1 q θ
  refine add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by linarith) ?_)
  split_ifs <;> norm_num

/-- Payment bounds: `U_n(q, θ) ≤ 1` for `n ≥ 1`. -/
theorem payment_le_one (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (q : Fin n → Grid) (θ : Fin n → Bool) : payment α q θ ≤ 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
  have h0 : 0 ≤ 1 / (n : ℝ) := by positivity
  unfold payment
  have := loss_nonneg hα0 hα1 q θ
  have hi : (if loss α q θ ≤ lstar α - zeta α n then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have e1 : 1 / (n : ℝ) * (1 - loss α q θ) ≤ 1 / n * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) h0
  have e2 : (1 - 1 / n : ℝ) * (if loss α q θ ≤ lstar α - zeta α n then 1 else 0) ≤
      (1 - 1 / n) * 1 := mul_le_mul_of_nonneg_left hi (by linarith)
  linarith

end Bounds

/-! ### Product weights -/

section Product
variable {n : ℕ} {X : Type*} [Fintype X]

/-- Marginalizing a product weight onto one coordinate. -/
lemma sum_prod_mul_coord (p : Fin n → X → ℝ) (hp1 : ∀ k, ∑ y, p k y = 1) (k : Fin n)
    (g : X → ℝ) :
    ∑ x : Fin n → X, (∏ j, p j (x j)) * g (x k) = ∑ y, p k y * g y := by
  have h := Fintype.prod_sum (fun j y ↦ p j y * if j = k then g y else 1)
  rw [Finset.prod_eq_single k (fun j _ hj ↦ by simp [hj, hp1 j]) (by simp)] at h
  simp only [↓reduceIte] at h
  rw [h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k]
  simp

lemma sum_prod_eq_one (p : Fin n → X → ℝ) (hp1 : ∀ k, ∑ y, p k y = 1) :
    ∑ x : Fin n → X, ∏ j, p j (x j) = 1 := by
  rw [← Fintype.prod_sum]; simp [hp1]

end Product

/-! ### Expected losses -/

section Expected
variable {α : ℝ} {n : ℕ}

lemma cw_nonneg (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (s : Fin n → Bool) (k : Fin n) (y : Bool) :
    0 ≤ cw α s k y := by
  unfold cw; split_ifs <;> linarith

lemma cw_sum (s : Fin n → Bool) (k : Fin n) : ∑ y, cw α s k y = 1 := by
  rw [Fintype.sum_bool]; unfold cw; cases s k <;> simp

lemma weight_sum (s : Fin n → Bool) : ∑ θ, weight α s θ = 1 :=
  sum_prod_eq_one (cw α s) (cw_sum s)

/-- Expected one-market Brier loss of reporting `v` given own signal `s k`. -/
def mloss (α : ℝ) (s : Fin n → Bool) (k : Fin n) (v : Grid) : ℝ :=
  ∑ y, cw α s k y * (v.val α - bval y) ^ 2

/-- The posterior report has expected one-market loss `ℓ*`. -/
lemma mloss_posterior (s : Fin n → Bool) (k : Fin n) :
    mloss α s k (posterior s k) = lstar α := by
  unfold mloss posterior cw lstar
  rw [Fintype.sum_bool]
  cases s k <;> simp [Grid.val, bval] <;> ring

/-- Any report has expected one-market loss `≥ ℓ*`, and `≥ ℓ* + κ` unless it is the
posterior report. -/
lemma mloss_ge (s : Fin n → Bool) (k : Fin n) (v : Grid) :
    lstar α ≤ mloss α s k v ∧ (v ≠ posterior s k → lstar α + kappa α ≤ mloss α s k v) := by
  have h4 : 0 ≤ kappa α := by unfold kappa; positivity
  have key : v = posterior s k ∨ mloss α s k v = lstar α + kappa α ∨
      mloss α s k v = lstar α + 4 * kappa α := by
    cases hs : s k <;> cases v <;>
      first
      | (left; simp [posterior, hs]; done)
      | (right; left; unfold mloss cw kappa lstar; rw [Fintype.sum_bool];
          simp [Grid.val, bval, hs]; ring; done)
      | (right; right; unfold mloss cw kappa lstar; rw [Fintype.sum_bool];
          simp [Grid.val, bval, hs]; ring)
  rcases key with h | h | h
  · subst h; rw [mloss_posterior]; exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
  · rw [h]; exact ⟨by linarith, fun _ ↦ le_rfl⟩
  · rw [h]; exact ⟨by linarith, fun _ ↦ by linarith⟩

lemma expected_loss (q : Fin n → Grid) (s : Fin n → Bool) :
    ∑ θ, weight α s θ * loss α q θ = (1 / n : ℝ) * ∑ k, mloss α s k (q k) := by
  unfold loss weight
  simp_rw [Finset.mul_sum, mul_left_comm _ (1 / (n : ℝ))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  exact sum_prod_mul_coord (cw α s) (cw_sum s) k (fun y ↦ ((q k).val α - bval y) ^ 2)

end Expected

/-! ### The bonus probability -/

section Bonus
variable {α : ℝ} {n : ℕ}

lemma kappa_pos (h1 : 1 / 2 < α) : 0 < kappa α := by
  unfold kappa; have : 0 < 2 * α - 1 := by linarith
  positivity

lemma kappa_lt (h1 : 1 / 2 < α) (h2 : α < 1) : kappa α < 1 := by
  unfold kappa; nlinarith

lemma exp_zeta (h1 : 1 / 2 < α) (h2 : α < 1) (hn : 1 ≤ n) :
    Real.exp (-2 * n * zeta α n ^ 2) = kappa α / n ^ 2 := by
  have hk := kappa_pos h1
  have hk1 := kappa_lt h1 h2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ (n : ℝ) ^ 2 / kappa α := by
    rw [le_div_iff₀ hk]; nlinarith
  have hlog : 0 ≤ Real.log ((n : ℝ) ^ 2 / kappa α) := Real.log_nonneg hx
  unfold zeta
  rw [Real.sq_sqrt (by positivity)]
  have : -2 * (n : ℝ) * (Real.log ((n : ℝ) ^ 2 / kappa α) / (2 * n)) =
      -Real.log ((n : ℝ) ^ 2 / kappa α) := by
    field_simp
  rw [this, Real.exp_neg, Real.exp_log (by linarith)]
  field_simp

/-- Every report wins the bonus with conditional probability at most `κ / n²`: its expected
loss is at least `ℓ*`, so winning requires a downward deviation of at least `ζ_n`, which by
Hoeffding's inequality has probability at most `exp(-2 n ζ_n²) = κ / n²`. -/
theorem bonus_prob_le (h1 : 1 / 2 < α) (h2 : α < 1) (hn : 1 ≤ n) (s : Fin n → Bool)
    (q : Fin n → Grid) :
    ∑ θ, weight α s θ * (if loss α q θ ≤ lstar α - zeta α n then 1 else 0) ≤
      kappa α / n ^ 2 := by
  have hα0 : 0 ≤ α := by linarith
  have hα1 : α ≤ 1 := by linarith
  have hH := hoeffding_average_lower (X := fun _ ↦ Bool) (by omega) (cw α s)
    (cw_nonneg hα0 hα1 s) (cw_sum s) (fun k y ↦ ((q k).val α - bval y) ^ 2)
    (fun k y ↦ term_mem hα0 hα1 (q k) y) (ξ := zeta α n) (Real.sqrt_nonneg _)
  rw [exp_zeta h1 h2 hn] at hH
  refine le_trans (Finset.sum_le_sum fun θ _ ↦ ?_) hH
  unfold weight
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ ↦ cw_nonneg hα0 hα1 s k _)
  split_ifs with ha hb hb
  · exact le_rfl
  · exfalso; apply hb
    have hm : ∀ k, lstar α ≤ ∑ y, cw α s k y * ((q k).val α - bval y) ^ 2 :=
      fun k ↦ (mloss_ge s k (q k)).1
    have hsum : (n : ℝ) * lstar α ≤ ∑ k, ∑ y, cw α s k y * ((q k).val α - bval y) ^ 2 := by
      calc (n : ℝ) * lstar α = ∑ _k : Fin n, lstar α := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hm k
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Finset.sum_sub_distrib, mul_sub]
    unfold loss at ha
    have : (1 / n : ℝ) * ((n : ℝ) * lstar α) ≤
        (1 / n : ℝ) * ∑ k, ∑ y, cw α s k y * ((q k).val α - bval y) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    rw [← mul_assoc, one_div_mul_cancel hn'.ne', one_mul] at this
    linarith
  · norm_num
  · exact le_rfl

end Bonus

/-! ### Proposition 5.2(i) -/

section Main
variable {α : ℝ} {n : ℕ}

lemma expectedPayment_eq (s : Fin n → Bool) (q : Fin n → Grid) :
    expectedPayment α s q = (1 / n : ℝ) * (1 - (1 / n : ℝ) * ∑ k, mloss α s k (q k)) +
      (1 - 1 / n : ℝ) *
        ∑ θ, weight α s θ * (if loss α q θ ≤ lstar α - zeta α n then 1 else 0) := by
  unfold expectedPayment payment
  rw [← expected_loss]
  have h : ∀ θ, weight α s θ * ((1 / n : ℝ) * (1 - loss α q θ) + (1 - 1 / n : ℝ) *
      (if loss α q θ ≤ lstar α - zeta α n then 1 else 0)) =
      weight α s θ * (1 / n : ℝ) - (1 / n : ℝ) * (weight α s θ * loss α q θ) +
      (1 - 1 / n : ℝ) * (weight α s θ *
        (if loss α q θ ≤ lstar α - zeta α n then 1 else 0)) := fun θ ↦ by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, weight_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma sum_mloss_posterior (s : Fin n → Bool) :
    ∑ k, mloss α s k (posterior s k) = n * lstar α := by
  simp [mloss_posterior]

lemma sum_mloss_ge (s : Fin n → Bool) (q : Fin n → Grid) (hq : q ≠ posterior s) :
    n * lstar α + kappa α ≤ ∑ k, mloss α s k (q k) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hq
  calc n * lstar α + kappa α = ∑ j, (lstar α + if j = k then kappa α else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k]; simp
    _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hj
        · subst hj; exact (mloss_ge s j (q j)).2 hk
        · simpa using (mloss_ge s j (q j)).1

/-- **Proposition 5.2(i)** (strict conditional optimality of truthful reports, with margin).
Under a binary forecasting structure with accuracy `α ∈ (1/2, 1)`, conditional on the own
signal vector `s`, the posterior report `p(s)` earns, under the universal Brier contract
`U_n`, at least `κ / n³` more in expectation than any other report `q ≠ p(s)`. -/
theorem truthful_strict_margin (h1 : 1 / 2 < α) (h2 : α < 1) (hn : 1 ≤ n)
    (s : Fin n → Bool) (q : Fin n → Grid) (hq : q ≠ posterior s) :
    expectedPayment α s q + kappa α / n ^ 3 ≤ expectedPayment α s (posterior s) := by
  have hα0 : 0 ≤ α := by linarith
  have hα1 : α ≤ 1 := by linarith
  have hk := kappa_pos h1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [expectedPayment_eq, expectedPayment_eq, sum_mloss_posterior]
  have hMq := sum_mloss_ge (α := α) s q hq
  have hBq := bonus_prob_le h1 h2 hn s q
  have hBp : 0 ≤ ∑ θ, weight α s θ *
      (if loss α (posterior s) θ ≤ lstar α - zeta α n then (1 : ℝ) else 0) := by
    refine Finset.sum_nonneg fun θ _ ↦ mul_nonneg
      (Finset.prod_nonneg fun k _ ↦ cw_nonneg hα0 hα1 s k _) ?_
    split_ifs <;> norm_num
  set Mq := ∑ k, mloss α s k (q k)
  set Bq := ∑ θ, weight α s θ * (if loss α q θ ≤ lstar α - zeta α n then (1 : ℝ) else 0)
  set Bp := ∑ θ, weight α s θ *
      (if loss α (posterior s) θ ≤ lstar α - zeta α n then (1 : ℝ) else 0)
  set c : ℝ := 1 / n with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; exact hn'
  have hn2 : kappa α / (n : ℝ) ^ 2 = kappa α * c ^ 2 := by rw [hc]; field_simp
  have hn3 : kappa α / (n : ℝ) ^ 3 = kappa α * c ^ 3 := by rw [hc]; field_simp
  have hnc : (n : ℝ) * c = 1 := by rw [hc]; field_simp
  rw [hn2] at hBq
  rw [hn3]
  have e1 : (1 - c) * Bq ≤ (1 - c) * (kappa α * c ^ 2) :=
    mul_le_mul_of_nonneg_left hBq (by linarith)
  have e2 : c * (c * (n * lstar α + kappa α)) ≤ c * (c * Mq) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMq hc0.le) hc0.le
  have e3 : 0 ≤ (1 - c) * Bp := mul_nonneg (by linarith) hBp
  have e4 : c * (c * (n * lstar α + kappa α)) = c * lstar α + kappa α * c ^ 2 := by
    linear_combination c * lstar α * hnc
  nlinarith

/-- The posterior report is optimal: it maximizes the conditional expected payment. -/
theorem truthful_optimal (h1 : 1 / 2 < α) (h2 : α < 1) (hn : 1 ≤ n)
    (s : Fin n → Bool) (q : Fin n → Grid) :
    expectedPayment α s q ≤ expectedPayment α s (posterior s) := by
  by_cases hq : q = posterior s
  · rw [hq]
  · have := truthful_strict_margin h1 h2 hn s q hq
    have : 0 < kappa α / (n : ℝ) ^ 3 := by
      have := kappa_pos h1; have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    linarith

/-- Uniqueness: any report that does as well as the posterior report is the posterior
report (Proposition 5.2(i), uniqueness of the optimum). -/
theorem truthful_unique (h1 : 1 / 2 < α) (h2 : α < 1) (hn : 1 ≤ n)
    (s : Fin n → Bool) (q : Fin n → Grid)
    (hq : expectedPayment α s (posterior s) ≤ expectedPayment α s q) :
    q = posterior s := by
  by_contra hne
  have := truthful_strict_margin h1 h2 hn s q hne
  have : 0 < kappa α / (n : ℝ) ^ 3 := by
    have := kappa_pos h1; have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  linarith

/-- The posterior report `p(s)` is the unique maximizer of the conditional expected payment
`q ↦ ∑_θ w_s(θ) U_n(q, θ)` (Proposition 5.2(i)). -/
theorem isOptimal_iff (h1 : 1 / 2 < α) (h2 : α < 1) (hn : 1 ≤ n)
    (s : Fin n → Bool) (q : Fin n → Grid) :
    (∀ q' : Fin n → Grid, expectedPayment α s q' ≤ expectedPayment α s q) ↔ q = posterior s := by
  constructor
  · intro h
    exact truthful_unique h1 h2 hn s q (h _)
  · rintro rfl q'
    exact truthful_optimal h1 h2 hn s q'

end Main


end Brier
end PrivateForecast
