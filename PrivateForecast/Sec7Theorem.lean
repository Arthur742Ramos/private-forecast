module

public import PrivateForecast.Sec7Basic
public import PrivateForecast.LeadingExample
public import PrivateForecast.Transfer

/-!
# Section 7: forecasts about one persistent state (Theorem 7.1)

* `jointMass P Q i a b = π{θ : ϕᵢ(θ) = a, ψᵢ(θ) = b}`, `bestMass P Q i a = max_b jointMass`,
  `rho P Q i = ρᵢ = 1 - ∑ₐ max_b π{ϕᵢ = a, ψᵢ = b}` and `maxRho P Q = maxᵢ ρᵢ`.
  The sums and maxima range over the values of `ϕᵢ` and `ψᵢ` on all states; values taken only
  on states of prior zero contribute `0`, so this is the paper's definition restricted to
  states of positive prior.
* `simError_fix_ge`: lower bound for every coupling and kernel, `eᵢ ≥ ρᵢ - (error of a
  classifier of the target sample)`.
* `simError_fix_le`: the conditionally independent coupling with the classify–predict–resample
  kernel gives `eᵢ ≤ ρᵢ + (error of a classifier of the source sample)`.
* `persistent_bounds` (**Theorem 7.1**, both directions), `persistent_abs`
  (`|R_n^fix - maxᵢ ρᵢ| ≤ C e^{-cn}`), `tendsto_fixCost` (`R_n^fix → maxᵢ ρᵢ`).
* `rho_leading`, `tendsto_fixCost_leading`: in Example 3.5, `ρᵢ = 0` and `R_n^fix → 0`.
-/

@[expose] public section


open scoped BigOperators Topology
open Finset Filter

noncomputable section
namespace PrivateForecast
namespace Persistent
open QIS
open scoped Classical

theorem conditional_apply_of_ne {X : Type*} [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (f : Law X) (h : mass p ≠ 0) (x : X) : conditional p hp f x = p x / mass p := by
  have := mass_mul_conditional p hp f x
  field_simp
  linarith

section Rho
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]

/-- The values of player `i`'s one-period experiment. -/
def laws {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] [∀ i, Nonempty (U i)]
    (P : Information Ω (Profile U)) (i : I) : Finset (Law (U i)) :=
  univ.image (phi P i)

theorem laws_nonempty {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    [∀ i, Nonempty (U i)] (P : Information Ω (Profile U)) (i : I) : (laws P i).Nonempty := by
  have := nonempty_state P
  exact univ_nonempty.image _

theorem phi_mem_laws {U : I → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    [∀ i, Nonempty (U i)] (P : Information Ω (Profile U)) (i : I) (θ : Ω) :
    phi P i θ ∈ laws P i :=
  mem_image_of_mem _ (mem_univ θ)

/-- `π{θ : ϕᵢ(θ) = a, ψᵢ(θ) = b}`. -/
def jointMass (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (i : I)
    (a : Law (S i)) (b : Law (T i)) : ℝ :=
  ∑ θ, if phi P i θ = a ∧ phi Q i θ = b then P.prior θ else 0

/-- `max_b π{ϕᵢ = a, ψᵢ = b}`. -/
def bestMass (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (i : I)
    (a : Law (S i)) : ℝ :=
  (laws Q i).sup' (laws_nonempty Q i) (jointMass P Q i a)

/-- `ρᵢ = 1 - ∑ₐ max_b π{θ : ϕᵢ(θ) = a, ψᵢ(θ) = b}`: the error of the best prediction of
`ψᵢ(θ)` from `ϕᵢ(θ)`. -/
def rho (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (i : I) : ℝ :=
  1 - ∑ a ∈ laws P i, bestMass P Q i a

/-- `maxᵢ ρᵢ`. -/
def maxRho [Nonempty I] (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) : ℝ :=
  univ.sup' univ_nonempty (rho P Q)

/-- `R_n^fix = R(μ^{(n)}, ν^{(n)})`. -/
abbrev fixCost (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (n : ℕ) : ℝ :=
  cost (fixPower P n) (fixPower Q n)

variable (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

theorem jointMass_nonneg (i : I) (a : Law (S i)) (b : Law (T i)) : 0 ≤ jointMass P Q i a b :=
  Finset.sum_nonneg fun θ _ ↦ by split_ifs <;> first | exact prior_nonneg' P θ | exact le_rfl

/-- Grouping states by the values of `(ϕᵢ, ψᵢ)`. -/
theorem sum_prior_eq (i : I) (G : Law (S i) → Law (T i) → ℝ) :
    ∑ θ, P.prior θ * G (phi P i θ) (phi Q i θ) =
      ∑ a ∈ laws P i, ∑ b ∈ laws Q i, jointMass P Q i a b * G a b := by
  simp only [jointMass, Finset.sum_mul]
  have h1 : ∀ a ∈ laws P i, ∑ b ∈ laws Q i, ∑ θ,
      (if phi P i θ = a ∧ phi Q i θ = b then P.prior θ else 0) * G a b =
      ∑ θ, ∑ b ∈ laws Q i, (if phi P i θ = a ∧ phi Q i θ = b then P.prior θ else 0) * G a b :=
    fun a _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  simp only [ite_and, ite_mul, zero_mul]
  rw [Finset.sum_eq_single_of_mem (phi P i θ) (phi_mem_laws P i θ)
    (fun a _ ha ↦ by simp [Ne.symm ha])]
  simp [Finset.sum_ite_eq, phi_mem_laws]

/-- If `H(a, ·)` is a nonnegative function with total mass at most one on the values of `ψᵢ`,
then `∑_{a,b} π{ϕᵢ = a, ψᵢ = b} H(a,b) ≤ 1 - ρᵢ`. -/
theorem sum_jointMass_le (i : I) (H : Law (S i) → Law (T i) → ℝ) (hH0 : ∀ a b, 0 ≤ H a b)
    (hH1 : ∀ a, ∑ b ∈ laws Q i, H a b ≤ 1) :
    ∑ a ∈ laws P i, ∑ b ∈ laws Q i, jointMass P Q i a b * H a b ≤ 1 - rho P Q i := by
  rw [rho, sub_sub_cancel]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hb : 0 ≤ bestMass P Q i a := by
    obtain ⟨b, hb⟩ := laws_nonempty Q i
    exact (jointMass_nonneg P Q i a b).trans (le_sup' (jointMass P Q i a) hb)
  calc ∑ b ∈ laws Q i, jointMass P Q i a b * H a b
      ≤ ∑ b ∈ laws Q i, bestMass P Q i a * H a b :=
        Finset.sum_le_sum fun b hb' ↦ mul_le_mul_of_nonneg_right
          (le_sup' (jointMass P Q i a) hb') (hH0 a b)
    _ = bestMass P Q i a * ∑ b ∈ laws Q i, H a b := by rw [Finset.mul_sum]
    _ ≤ bestMass P Q i a * 1 := mul_le_mul_of_nonneg_left (hH1 a) hb
    _ = bestMass P Q i a := mul_one _

theorem rho_nonneg (i : I) : 0 ≤ rho P Q i := by
  have h := sum_prior_eq P Q i (fun _ _ ↦ 1)
  simp only [mul_one, sum_prior'] at h
  rw [rho, sub_nonneg, h]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sup'_le _ _ fun b hb ↦ ?_
  exact Finset.single_le_sum (f := jointMass P Q i a)
    (fun b _ ↦ jointMass_nonneg P Q i a b) hb

theorem maxRho_nonneg [Nonempty I] : 0 ≤ maxRho P Q :=
  (rho_nonneg P Q (Classical.arbitrary I)).trans (le_sup' (rho P Q) (mem_univ _))

/-- If `ψᵢ` is a function of `ϕᵢ` on states of positive prior, then `ρᵢ = 0`. -/
theorem rho_eq_zero_of_function (i : I) (f : Law (S i) → Law (T i))
    (hf : ∀ θ, P.prior θ ≠ 0 → f (phi P i θ) = phi Q i θ) : rho P Q i = 0 := by
  have h := sum_prior_eq P Q i (fun a b ↦ if f a = b then 1 else 0)
  have hl : ∑ θ, P.prior θ * (if f (phi P i θ) = phi Q i θ then (1 : ℝ) else 0) = 1 := by
    refine (Finset.sum_congr rfl fun θ _ ↦ ?_).trans (sum_prior' P)
    by_cases hθ : P.prior θ = 0
    · simp [hθ]
    · simp [hf θ hθ]
  rw [hl] at h
  have h2 := sum_jointMass_le P Q i (fun a b ↦ if f a = b then 1 else 0)
    (fun a b ↦ by split_ifs <;> norm_num)
    (fun a ↦ by rw [Finset.sum_ite_eq]; split_ifs <;> norm_num)
  have := rho_nonneg P Q i
  linarith

/-- If `ϕᵢ` is one-to-one, then `ρᵢ = 0`. -/
theorem rho_eq_zero_of_injective (i : I) (h : Function.Injective (phi P i)) : rho P Q i = 0 := by
  have := nonempty_state P
  exact rho_eq_zero_of_function P Q i (fun a ↦ phi Q i (Function.invFun (phi P i) a))
    fun θ _ ↦ by rw [Function.leftInverse_invFun h θ]

end Rho

/-! ## Lower bound -/

section Lower
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

/-- The error probability of classifying player `i`'s target sample by the nearest value of
`ψᵢ`. -/
def lowErr (i : I) (n : ℕ) : ℝ :=
  ∑ θ, Q.prior θ * ∑ z : Fin n → T i, (∏ k, phi Q i θ (z k)) *
    (if classify (laws Q i) (laws_nonempty Q i) z = phi Q i θ then 0 else 1)

theorem lowErr_nonneg (i : I) (n : ℕ) : 0 ≤ lowErr Q i n :=
  Finset.sum_nonneg fun θ _ ↦ mul_nonneg (prior_nonneg' Q θ) (Finset.sum_nonneg fun z _ ↦
    mul_nonneg (prod_nonneg fun k _ ↦ (phi Q i θ).nonneg _) (by split_ifs <;> norm_num))

theorem lowErr_expSmall (i : I) : ExpSmall (lowErr Q i) :=
  ExpSmall.sum univ _ fun θ _ ↦
    (classify_error (laws Q i) (laws_nonempty Q i) (phi_mem_laws Q i θ)).const_mul
      (prior_nonneg' Q θ)

/-- **Lower bound of Theorem 7.1.** For every coupling and every private kernel, player `i`'s
simulation error is at least `ρᵢ` minus the error of classifying its target sample. -/
theorem simError_fix_ge (n : ℕ)
    (C : Coupling (fixPower P n) (fixPower Q n)) (i : I)
    (g : (Fin n → S i) → Law (Fin n → T i)) :
    rho P Q i - lowErr Q i n ≤ simError C i g := by
  set cl := fun z : Fin n → T i ↦ classify (laws Q i) (laws_nonempty Q i) z
  let F : Ω → Profile (fun i ↦ Fin n → S i) → (Fin n → T i) → ℝ :=
    fun θ _ z ↦ if cl z = phi Q i θ then 1 else 0
  have h := event_le_simulated C (fun s ↦ s i) (fun t ↦ t i) g F
    (fun _ _ _ ↦ by simp only [F]; split_ifs <;> norm_num)
    (fun _ _ _ ↦ by simp only [F]; split_ifs <;> norm_num)
  -- the coupling side
  have hL : ∑ θ, ∑ s, ∑ t, C.weight θ s t * F θ s (t i) = 1 - lowErr Q i n := by
    have e1 : ∀ θ, ∑ s, ∑ t, C.weight θ s t * F θ s (t i) =
        Q.prior θ * ∑ z : Fin n → T i, (∏ k, phi Q i θ (z k)) *
          (if cl z = phi Q i θ then 1 else 0) := by
      intro θ
      rw [Finset.sum_comm, ← sum_fixPower_comp Q n i θ
        (fun z ↦ if cl z = phi Q i θ then 1 else 0)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      show ∑ s, C.weight θ s t * (if cl (t i) = phi Q i θ then 1 else 0) = _
      rw [← Finset.sum_mul, C.right]
    rw [Finset.sum_congr rfl fun θ _ ↦ e1 θ]
    rw [lowErr, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun θ _ ↦ ?_).trans (sum_prior' Q)
    rw [← mul_add, ← Finset.sum_add_distrib]
    conv_rhs => rw [← mul_one (Q.prior θ)]
    congr 1
    refine Eq.trans ?_ (sum_prod_eq_one (phi Q i θ) n)
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> ring
  -- the simulated side
  let H : Law (S i) → Law (T i) → ℝ := fun a b ↦
    ∑ x : Fin n → S i, (∏ k, a (x k)) * ∑ z, g x z * (if cl z = b then 1 else 0)
  have hR : ∑ θ, ∑ s, ∑ z, (fixPower P n).weight θ s * g (s i) z * F θ s z ≤
      1 - rho P Q i := by
    have e2 : ∀ θ, ∑ s, ∑ z, (fixPower P n).weight θ s * g (s i) z * F θ s z =
        P.prior θ * H (phi P i θ) (phi Q i θ) := by
      intro θ
      have := sum_fixPower_comp P n i θ
        (fun x ↦ ∑ z, g x z * (if cl z = phi Q i θ then 1 else 0))
      simp only [H]
      rw [← this]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [F]; ring
    simp_rw [e2]
    rw [sum_prior_eq P Q i H]
    refine sum_jointMass_le P Q i H (fun a b ↦ Finset.sum_nonneg fun x _ ↦
      mul_nonneg (prod_nonneg fun k _ ↦ a.nonneg _) (Finset.sum_nonneg fun z _ ↦
        mul_nonneg ((g x).nonneg z) (by split_ifs <;> norm_num))) fun a ↦ le_of_eq ?_
    simp only [H]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ ?_) (sum_prod_eq_one a n)
    have hc : ∀ z : Fin n → T i, ∑ b ∈ laws Q i, (if cl z = b then (1 : ℝ) else 0) = 1 :=
      fun z ↦ by
        rw [Finset.sum_ite_eq (laws Q i) (cl z) (fun _ ↦ (1 : ℝ))]
        simp [cl, classify_mem]
    have : ∑ z, g x z = 1 := (g x).sum_one
    have hx : ∑ b ∈ laws Q i, ∑ z, g x z * (if cl z = b then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_comm]; simp only [← Finset.mul_sum, hc, mul_one, this]
    rw [← Finset.mul_sum, hx, mul_one]
  have : 1 - lowErr Q i n ≤ 1 - rho P Q i + simError C i g := by
    rw [← hL]; exact h.trans (add_le_add_left hR _)
  linarith

end Lower

/-! ## Upper bound -/

section Upper
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

/-- A most likely value of `ψᵢ` given `ϕᵢ = a` (ties broken arbitrarily). -/
def pred (i : I) (a : Law (S i)) : Law (T i) :=
  Classical.choose ((laws Q i).exists_max_image (jointMass P Q i a) (laws_nonempty Q i))

theorem pred_mem (i : I) (a : Law (S i)) : pred P Q i a ∈ laws Q i :=
  (Classical.choose_spec ((laws Q i).exists_max_image (jointMass P Q i a)
    (laws_nonempty Q i))).1

theorem bestMass_eq (i : I) (a : Law (S i)) :
    bestMass P Q i a = jointMass P Q i a (pred P Q i a) :=
  le_antisymm (Finset.sup'_le _ _ fun b hb ↦ (Classical.choose_spec ((laws Q i).exists_max_image
    (jointMass P Q i a) (laws_nonempty Q i))).2 b hb) (le_sup' _ (pred_mem P Q i a))

/-- Player `i`'s kernel: classify the source sample by the nearest value `â` of `ϕᵢ`, predict
a most likely value `b̂` of `ψᵢ` given `ϕᵢ = â`, and output an i.i.d. sample from `b̂`. -/
def kernel (i : I) (n : ℕ) (x : Fin n → S i) : Law (Fin n → T i) :=
  iid (pred P Q i (classify (laws P i) (laws_nonempty P i) x)) n

/-- The error probability of classifying player `i`'s source sample. -/
def upErr (i : I) (n : ℕ) : ℝ :=
  ∑ θ, P.prior θ * ∑ x : Fin n → S i, (∏ k, phi P i θ (x k)) *
    (if classify (laws P i) (laws_nonempty P i) x = phi P i θ then 0 else 1)

theorem upErr_nonneg (i : I) (n : ℕ) : 0 ≤ upErr P i n :=
  Finset.sum_nonneg fun θ _ ↦ mul_nonneg (prior_nonneg' P θ) (Finset.sum_nonneg fun z _ ↦
    mul_nonneg (prod_nonneg fun k _ ↦ (phi P i θ).nonneg _) (by split_ifs <;> norm_num))

theorem upErr_expSmall (i : I) : ExpSmall (upErr P i) :=
  ExpSmall.sum univ _ fun θ _ ↦
    (classify_error (laws P i) (laws_nonempty P i) (phi_mem_laws P i θ)).const_mul
      (prior_nonneg' P θ)

/-- The conditionally independent coupling of `μ^{(n)}` and `ν^{(n)}`. -/
def fixCoupling (hprior : P.prior = Q.prior) (n : ℕ) :
    Coupling (fixPower P n) (fixPower Q n) :=
  independentCoupling (fixPower P n) (fixPower Q n) (fixPower_prior_eq hprior n) uniform

theorem sum_abs_sub_le_two {X : Type*} [Fintype X] (p q : Law X) :
    ∑ x, |p x - q x| ≤ 2 := by
  calc ∑ x, |p x - q x| ≤ ∑ x, (p x + q x) := Finset.sum_le_sum fun x _ ↦ by
        rw [abs_le]; constructor <;> linarith [p.nonneg x, q.nonneg x]
    _ = 2 := by
        rw [Finset.sum_add_distrib]
        have h1 : ∑ x, p x = 1 := p.sum_one
        have h2 : ∑ x, q x = 1 := q.sum_one
        rw [h1, h2]; norm_num

/-- Under the conditionally independent coupling, the simulation error of a kernel `g` is at
most the probability that `g` does not output an i.i.d. sample from `ψᵢ(θ)`. -/
theorem simError_fixCoupling_le (hprior : P.prior = Q.prior) (n : ℕ) (i : I)
    (g : (Fin n → S i) → Law (Fin n → T i)) :
    simError (fixCoupling P Q hprior n) i g ≤
      ∑ θ, ∑ s, (fixPower P n).weight θ s * (if g (s i) = iid (phi Q i θ) n then 0 else 1) := by
  rw [simError_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Finset.sum_mul]
  refine Finset.sum_le_sum fun θ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hw := (fixPower P n).nonneg θ s
  by_cases hθ : P.prior θ = 0
  · have h0 : (fixPower P n).weight θ s = 0 := fixPower_weight_eq_zero P n hθ s
    simp [fixCoupling, independentCoupling, h0]
  have hmass : mass ((fixPower Q n).weight θ) = P.prior θ := by
    change (fixPower Q n).prior θ = _
    rw [fixPower_prior, hprior]
  have hz : ∀ z : Fin n → T i,
      (∑ t, if t i = z then (fixCoupling P Q hprior n).weight θ s t else 0) =
        (fixPower P n).weight θ s * iid (phi Q i θ) n z := by
    intro z
    have hne : mass ((fixPower Q n).weight θ) ≠ 0 := by rw [hmass]; exact hθ
    have hc : ∀ t, (fixCoupling P Q hprior n).weight θ s t =
        (fixPower P n).weight θ s * ((fixPower Q n).weight θ t / P.prior θ) := by
      intro t
      show (fixPower P n).weight θ s * conditional _ _ _ t = _
      rw [conditional_apply_of_ne _ _ hne, hmass]
    simp only [hc]
    have := sum_fixPower_ite Q n i θ z
    rw [← hprior] at this
    have e : ∀ t : Profile (fun i ↦ Fin n → T i), (if t i = z then (fixPower P n).weight θ s *
        ((fixPower Q n).weight θ t / P.prior θ) else 0) = (fixPower P n).weight θ s /
          P.prior θ * (if t i = z then (fixPower Q n).weight θ t else 0) := by
      intro t; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun t _ ↦ e t, ← Finset.mul_sum, this, iid_apply]
    field_simp
  simp only [hz]
  have he : ∀ z : Fin n → T i, |(fixPower P n).weight θ s * iid (phi Q i θ) n z -
      g (s i) z * (fixPower P n).weight θ s| =
        (fixPower P n).weight θ s * |iid (phi Q i θ) n z - g (s i) z| := by
    intro z
    rw [← abs_of_nonneg hw, ← abs_mul, abs_of_nonneg hw]
    congr 1; ring
  simp only [he, ← Finset.mul_sum]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hw
  by_cases hg : g (s i) = iid (phi Q i θ) n
  · simp [hg]
  · simp only [hg, ↓reduceIte, one_mul]
    exact sum_abs_sub_le_two _ _

/-- **Upper bound of Theorem 7.1.** Under the conditionally independent coupling, the
classify–predict–resample kernel has simulation error at most `ρᵢ` plus the error of
classifying the source sample. -/
theorem simError_fix_le (hprior : P.prior = Q.prior) (n : ℕ) (i : I) :
    simError (fixCoupling P Q hprior n) i (kernel P Q i n) ≤ rho P Q i + upErr P i n := by
  refine (simError_fixCoupling_le P Q hprior n i _).trans ?_
  set cl := fun x : Fin n → S i ↦ classify (laws P i) (laws_nonempty P i) x
  have hpt : ∀ θ (x : Fin n → S i),
      (if kernel P Q i n x = iid (phi Q i θ) n then (0 : ℝ) else 1) ≤
        (if cl x = phi P i θ then 0 else 1) +
          (if pred P Q i (phi P i θ) = phi Q i θ then 0 else 1) := by
    intro θ x
    by_cases h1 : cl x = phi P i θ
    · by_cases h2 : pred P Q i (phi P i θ) = phi Q i θ
      · have : kernel P Q i n x = iid (phi Q i θ) n := by
          simp only [kernel]
          simp only [cl] at h1
          rw [h1, h2]
        simp only [this, ↓reduceIte]; split_ifs; norm_num
      · simp only [h2, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
  calc ∑ θ, ∑ s, (fixPower P n).weight θ s *
        (if kernel P Q i n (s i) = iid (phi Q i θ) n then 0 else 1)
      ≤ ∑ θ, ∑ s, (fixPower P n).weight θ s * ((if cl (s i) = phi P i θ then 0 else 1) +
          (if pred P Q i (phi P i θ) = phi Q i θ then 0 else 1)) :=
        Finset.sum_le_sum fun θ _ ↦ Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (hpt θ (s i)) ((fixPower P n).nonneg θ s)
    _ = upErr P i n + ∑ θ, P.prior θ * (if pred P Q i (phi P i θ) = phi Q i θ then 0 else 1) := by
        rw [upErr, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [sum_fixPower_comp P n i θ (fun x ↦ (if cl x = phi P i θ then 0 else 1) +
          (if pred P Q i (phi P i θ) = phi Q i θ then 0 else 1))]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prod_eq_one, one_mul]
        rfl
    _ = upErr P i n + rho P Q i := by
        congr 1
        have h := sum_prior_eq P Q i (fun a b ↦ if pred P Q i a = b then 0 else 1)
        have h1 := sum_prior_eq P Q i (fun _ _ ↦ 1)
        simp only [mul_one, sum_prior'] at h1
        have e : ∀ a ∈ laws P i, ∑ b ∈ laws Q i, jointMass P Q i a b *
            (if pred P Q i a = b then 0 else 1) =
              ∑ b ∈ laws Q i, jointMass P Q i a b - bestMass P Q i a := by
          intro a _
          have : ∀ b ∈ laws Q i, jointMass P Q i a b * (if pred P Q i a = b then 0 else 1) =
              jointMass P Q i a b - (if pred P Q i a = b then jointMass P Q i a b else 0) := by
            intro b _; split_ifs <;> ring
          rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_ite_eq,
            ite_eq_left_iff.mpr (fun h ↦ absurd (pred_mem P Q i a) h), bestMass_eq]
        rw [h, rho, Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← h1]
    _ = rho P Q i + upErr P i n := add_comm _ _

end Upper

/-! ## Theorem 7.1 -/

section Main
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

/-- Statistical upper bound: `η(μ^{(n)}, ν^{(n)}) ≤ maxᵢ ρᵢ + ∑ᵢ (source classification
error)`. -/
theorem eta_fix_le (hprior : P.prior = Q.prior) (n : ℕ) :
    eta (fixPower P n) (fixPower Q n) ≤ maxRho P Q + ∑ i, upErr P i n := by
  have hE : ∀ i, upErr P i n ≤ ∑ j, upErr P j n := fun i ↦
    Finset.single_le_sum (f := fun j ↦ upErr P j n) (fun j _ ↦ upErr_nonneg P j n) (mem_univ i)
  have hv : 0 ≤ maxRho P Q + ∑ i, upErr P i n :=
    add_nonneg (maxRho_nonneg P Q) (Finset.sum_nonneg fun j _ ↦ upErr_nonneg P j n)
  refine QIS.IndependentProduct.eta_le_feasible (fun i (s : Profile (fun i ↦ Fin n → S i)) ↦ s i)
    (fun i (t : Profile (fun i ↦ Fin n → T i)) ↦ t i) hv (fixCoupling P Q hprior n)
    (fun i ↦ kernel P Q i n) fun i ↦ ?_
  refine (simError_fix_le P Q hprior n i).trans (add_le_add ?_ (hE i))
  exact le_sup' (rho P Q) (mem_univ i)

/-- Statistical lower bound: `η(μ^{(n)}, ν^{(n)}) ≥ maxᵢ ρᵢ - ∑ᵢ (target classification
error)`. -/
theorem eta_fix_ge (hprior : P.prior = Q.prior) (n : ℕ) :
    maxRho P Q - ∑ i, lowErr Q i n ≤ eta (fixPower P n) (fixPower Q n) := by
  have hne := Comparison.free_nonempty (fixPower P n) (fixPower Q n)
    (fun i (s : Profile (fun i ↦ Fin n → S i)) ↦ s i)
    (fun i (t : Profile (fun i ↦ Fin n → T i)) ↦ t i) (fun _ ↦ uniform)
    (fixCoupling P Q hprior n)
  unfold eta Comparison.eta
  refine le_csInf hne ?_
  rintro b ⟨-, C, g, hg⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := I)) (rho P Q)
  have h1 := simError_fix_ge P Q n C i (g i)
  have h2 : lowErr Q i n ≤ ∑ j, lowErr Q j n :=
    Finset.single_le_sum (f := fun j ↦ lowErr Q j n) (fun j _ ↦ lowErr_nonneg Q j n) (mem_univ i)
  have h3 := hg i
  rw [maxRho, hi]
  linarith

/-- **Theorem 7.1 (persistent state), both directions.** There are `c, C > 0` such that for
all `n ≥ 1`, `maxᵢ ρᵢ - C e^{-cn} ≤ R_n^fix ≤ maxᵢ ρᵢ + C e^{-cn}`. -/
theorem persistent_bounds (hprior : P.prior = Q.prior) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      maxRho P Q - C * Real.exp (-c * n) ≤ fixCost P Q n ∧
        fixCost P Q n ≤ maxRho P Q + C * Real.exp (-c * n) := by
  obtain ⟨c, hc, C, hC, h⟩ :=
    (ExpSmall.sum univ _ fun i _ ↦ upErr_expSmall P i).add
      (ExpSmall.sum univ _ fun i _ ↦ lowErr_expSmall Q i)
  refine ⟨c, hc, C + 1, by positivity, fun n hn ↦ ?_⟩
  have hb := h n hn
  have hu0 : 0 ≤ ∑ i, upErr P i n := Finset.sum_nonneg fun j _ ↦ upErr_nonneg P j n
  have hl0 : 0 ≤ ∑ i, lowErr Q i n := Finset.sum_nonneg fun j _ ↦ lowErr_nonneg Q j n
  have he : 0 ≤ Real.exp (-c * n) := (Real.exp_pos _).le
  unfold fixCost cost
  rw [operational_eq_statistical _ _ (fixPower_prior_eq hprior n)]
  have := eta_fix_le P Q hprior n
  have := eta_fix_ge P Q hprior n
  constructor <;> nlinarith

/-- **Theorem 7.1.** `|R_n^fix - maxᵢ ρᵢ| ≤ C e^{-cn}` for all `n ≥ 1`. -/
theorem persistent_abs (hprior : P.prior = Q.prior) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |fixCost P Q n - maxRho P Q| ≤ C * Real.exp (-c * n) := by
  obtain ⟨c, hc, C, hC, h⟩ := persistent_bounds P Q hprior
  refine ⟨c, hc, C, hC, fun n hn ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩ <;> linarith [h n hn]

/-- **Corollary of Theorem 7.1.** `R_n^fix → maxᵢ ρᵢ`. -/
theorem tendsto_fixCost (hprior : P.prior = Q.prior) :
    Tendsto (fixCost P Q) atTop (𝓝 (maxRho P Q)) := by
  obtain ⟨c, hc, C, hC, h⟩ := persistent_bounds P Q hprior
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-c * n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
    exact Real.tendsto_exp_atBot.comp this
  have hlow : Tendsto (fun n : ℕ ↦ maxRho P Q - C * Real.exp (-c * n)) atTop
      (𝓝 (maxRho P Q)) := by
    simpa using (tendsto_const_nhds (x := maxRho P Q)).sub (hexp.const_mul C)
  have hup : Tendsto (fun n : ℕ ↦ maxRho P Q + C * Real.exp (-c * n)) atTop
      (𝓝 (maxRho P Q)) := by
    simpa using (tendsto_const_nhds (x := maxRho P Q)).add (hexp.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn using (h n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn using (h n hn).2

/-- If every player's source experiment is one-to-one in the state, then `R_n^fix → 0`. -/
theorem tendsto_fixCost_zero_of_injective (hprior : P.prior = Q.prior)
    (h : ∀ i, Function.Injective (phi P i)) : Tendsto (fixCost P Q) atTop (𝓝 0) := by
  have : maxRho P Q = 0 := by
    unfold maxRho
    simp only [rho_eq_zero_of_injective P Q _ (h _)]
    exact Finset.sup'_const _ _
  rw [← this]
  exact tendsto_fixCost P Q hprior

end Main

/-! ## Example 3.5 with a persistent state -/

theorem phi_leading (i : Fin 2) (θ : Bool) :
    phi privateForecasts i θ true = acc θ true := by
  have hp : privateForecasts.prior θ = 1 / 2 := by
    cases θ <;> simp [Information.prior, mass, sum_pair, privateForecasts, acc] <;> norm_num
  rw [phi_apply _ _ (by rw [hp]; norm_num), hp]
  fin_cases i <;> cases θ <;> simp [marg, sum_pair, privateForecasts, acc] <;> norm_num

theorem phi_leading_injective (i : Fin 2) : Function.Injective (phi privateForecasts i) := by
  intro θ θ' h
  have := congrArg (fun L : Law Bool ↦ L.weight true) h
  simp only [phi_leading] at this
  cases θ <;> cases θ' <;> simp_all [acc] <;> norm_num at this

/-- **Example 3.5, persistent state.** Each firm's forecasts identify the state, so
`ρᵢ = 0`. -/
theorem rho_leading (i : Fin 2) : rho privateForecasts commonForecast i = 0 :=
  rho_eq_zero_of_injective _ _ i (phi_leading_injective i)

/-- **Example 3.5, persistent state.** `R_n^fix → 0` (whereas `R_n → 1/2` with independent
markets, `tendsto_marketCost_leading`). -/
theorem tendsto_fixCost_leading :
    Tendsto (fixCost privateForecasts commonForecast) atTop (𝓝 0) :=
  tendsto_fixCost_zero_of_injective _ _ same_prior phi_leading_injective

end Persistent
end PrivateForecast
end
