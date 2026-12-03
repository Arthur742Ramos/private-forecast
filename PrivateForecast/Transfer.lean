module

public import PrivateForecast.Separation
public import PrivateForecast.Hoeffding

/-!
# Tools for the lower bound of Theorem 3.2

* `event_le_simulated`: the probability under a coupling of an event that depends only on
  the state, the source profile and one player's new signal exceeds its probability under
  private simulation by at most that player's simulation error.
* `concentration`: a two-sided Hoeffding bound for centred `[-1, 1]`-valued independent
  coordinates, in the form used below.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

section Transfer
variable {Ω S T O N : Type} [Fintype Ω] [Fintype S] [Fintype T] [Fintype O] [Fintype N]
  {P : Information Ω S} {Q : Information Ω T}

/-- **Event transfer.** For `F` with values in `[0,1]`, the coupling expectation of
`F(θ, s, n(t))` exceeds the simulated expectation by at most the row distance. -/
theorem event_le_simulated (C : Coupling P Q) (o : S → O) (n : T → N) (g : O → Law N)
    (F : Ω → S → N → ℝ) (hF0 : ∀ ω s z, 0 ≤ F ω s z) (hF1 : ∀ ω s z, F ω s z ≤ 1) :
    ∑ ω, ∑ s, ∑ t, C.weight ω s t * F ω s (n t) ≤
      (∑ ω, ∑ s, ∑ z, P.weight ω s * g (o s) z * F ω s z) + Rows.distance (C.rows o n) g := by
  classical
  let p : O × N × (Ω × S) → ℝ := fun y ↦ C.rows o n y.1 y.2.1 y.2.2
  let q : O × N × (Ω × S) → ℝ := fun y ↦ g y.1 y.2.1 * Rows.old (C.rows o n) y.1 y.2.2
  have swap : ∀ (G : O → N → Ω × S → ℝ), ∑ y : O × N × (Ω × S), G y.1 y.2.1 y.2.2 =
      ∑ ω, ∑ s, ∑ r, ∑ z, G r z (ω, s) := by
    intro G
    simp only [Fintype.sum_prod_type]
    calc ∑ r, ∑ z, ∑ ω, ∑ s, G r z (ω, s) = ∑ r, ∑ ω, ∑ s, ∑ z, G r z (ω, s) := by
          refine sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          exact sum_congr rfl fun ω _ ↦ Finset.sum_comm
      _ = ∑ ω, ∑ r, ∑ s, ∑ z, G r z (ω, s) := Finset.sum_comm
      _ = _ := sum_congr rfl fun ω _ ↦ Finset.sum_comm
  have hp : ∀ (h : Ω × S → N → ℝ), ∑ y, p y * h y.2.2 y.2.1 =
      ∑ ω, ∑ s, ∑ t, C.weight ω s t * h (ω, s) (n t) := by
    intro h
    rw [swap (fun r z x ↦ C.rows o n r z x * h x z)]
    refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun s _ ↦ ?_
    simp only [Coupling.rows, ite_mul, zero_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    simp
  have hq : ∀ (h : Ω × S → N → ℝ), ∑ y, q y * h y.2.2 y.2.1 =
      ∑ ω, ∑ s, ∑ z, P.weight ω s * g (o s) z * h (ω, s) z := by
    intro h
    rw [swap (fun r z x ↦ g r z * Rows.old (C.rows o n) r x * h x z)]
    refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun s _ ↦ ?_
    simp only [Coupling.old_rows, mul_ite, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, ite_true]
    refine sum_congr rfl fun z _ ↦ ?_
    ring
  have hmass : mass p = mass q := by
    have h1 := hp (fun _ _ ↦ 1)
    have h2 := hq (fun _ _ ↦ 1)
    simp only [mul_one] at h1 h2
    unfold mass
    rw [h1, h2]
    refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun s _ ↦ ?_
    rw [C.left, ← Finset.mul_sum]
    have : ∑ z, g (o s) z = 1 := (g (o s)).sum_one
    rw [this, mul_one]
  have hT := test_bound p q (fun y ↦ F y.2.2.1 y.2.2.2 y.2.1) hmass (fun y ↦ hF0 _ _ _)
    (fun y ↦ hF1 _ _ _)
  have htv : tv p q = Rows.distance (C.rows o n) g := by
    unfold tv Rows.distance
    simp only [p, q, Fintype.sum_prod_type, tv]
    rw [Finset.sum_div]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_div]
  have e1 := hp (fun x z ↦ F x.1 x.2 z)
  have e2 := hq (fun x z ↦ F x.1 x.2 z)
  rw [e1, e2, htv] at hT
  linarith

end Transfer

section Concentration
variable {X : Type*} [Fintype X]

/-- Hoeffding's inequality for centred coordinates with values in `[-1, 1]`. -/
theorem concentration {n : ℕ} (hn : 0 < n) (p : Fin n → X → ℝ) (hp : ∀ k y, 0 ≤ p k y)
    (hp1 : ∀ k, ∑ y, p k y = 1) (f : Fin n → X → ℝ) (hf : ∀ k y, |f k y| ≤ 1)
    (hmean : ∀ k, ∑ y, p k y * f k y = 0) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∑ x : Fin n → X, (∏ k, p k (x k)) * (if n * ξ ≤ |∑ k, f k (x k)| then 1 else 0) ≤
      2 * Real.exp (-(ξ ^ 2 / 2) * n) := by
  have h := hoeffding_finite_abs' p hp hp1 f (fun _ ↦ -1) (fun _ ↦ 1)
    (fun k y ↦ ⟨(abs_le.mp (hf k y)).1, (abs_le.mp (hf k y)).2⟩)
    (by simp [hn]) (t := n * ξ) (by positivity)
  have hD : ∑ _k : Fin n, ((1 : ℝ) - -1) ^ 2 = 4 * (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hD] at h
  have he : -2 * ((n : ℝ) * ξ) ^ 2 / (4 * n) = -(ξ ^ 2 / 2) * n := by field_simp; ring
  rw [he] at h
  refine le_of_eq_of_le (sum_congr rfl fun x _ ↦ ?_) h
  simp [hmean]

end Concentration
end PrivateForecast
end
