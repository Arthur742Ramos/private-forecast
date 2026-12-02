module

public import PrivateForecast.UpperBound

/-!
# Lemma 2.5 (products) and Remark 2.4

* `eta_le_of_relabel`, `cost_relabel`: the statistical and operational costs are invariant under
  relabelling states and each player's signals by bijections.
* `cost_product_bounds`: QIS's two-factor bound in our notation,
  `max {R(μ,ν), R(μ',ν')} ≤ R(μ ⊗ μ', ν ⊗ ν') ≤ 1 - (1 - R(μ,ν)) (1 - R(μ',ν'))`.
* `marketCost_succ_bounds`: `max {R_1, R_n} ≤ R_{n+1} ≤ 1 - (1 - R_1)(1 - R_n)`, through the
  identification of `μ^{⊗(n+1)}` with `μ ⊗ μ^{⊗ n}` (`power_succ_weight`).
* **Lemma 2.5** `marketCost_mono` (`R_n ≤ R_{n+1}`, hence `Monotone`), `marketCost_one`
  (`R_1 = R(μ, ν)`), `marketCost_le_one_sub_pow` (`R_n ≤ 1 - (1 - R_1)^n` for `n ≥ 1`).
* **Remark 2.4(a)** `cost_eq_zero_iff`: `R(μ,ν) = 0 ↔` the grand coalition is compatible
  (individual sufficiency). **Remark 2.4(c)** `cost_triangle`: `R(μ,ξ) ≤ R(μ,ν) + R(ν,ξ)`.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS QIS.IndependentProduct

section Relabel
variable {I Ω Ω' : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Ω']
  {S T S' T' : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, Fintype (S' i)]
  [∀ i, Fintype (T' i)]

theorem sum_relabel (eΩ : Ω ≃ Ω') (e : ∀ i, S i ≃ S' i) (H : Ω' → Profile S' → ℝ) :
    ∑ ω', ∑ s', H ω' s' = ∑ ω, ∑ s : Profile S, H (eΩ ω) (fun i ↦ e i (s i)) := by
  rw [← Fintype.sum_equiv eΩ (fun ω ↦ ∑ s', H (eΩ ω) s') _ (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  exact (Fintype.sum_equiv (Equiv.piCongrRight e) _ _ (fun s ↦ rfl)).symm

theorem sum_profile_relabel (e : ∀ i, T i ≃ T' i) (H : Profile T' → ℝ) :
    ∑ t', H t' = ∑ t : Profile T, H (fun i ↦ e i (t i)) :=
  (Fintype.sum_equiv (Equiv.piCongrRight e) _ _ (fun _ ↦ rfl)).symm

variable (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
  (P' : Information Ω' (Profile S')) (Q' : Information Ω' (Profile T'))
  (eΩ : Ω ≃ Ω') (eS : ∀ i, S i ≃ S' i) (eT : ∀ i, T i ≃ T' i)

/-- Relabelled coupling. -/
def relabelCoupling
    (hP : ∀ ω s, P'.weight (eΩ ω) (fun i ↦ eS i (s i)) = P.weight ω s)
    (hQ : ∀ ω t, Q'.weight (eΩ ω) (fun i ↦ eT i (t i)) = Q.weight ω t)
    (C : Coupling P Q) : Coupling P' Q' where
  weight ω' s' t' := C.weight (eΩ.symm ω') (fun i ↦ (eS i).symm (s' i))
    (fun i ↦ (eT i).symm (t' i))
  nonneg _ _ _ := C.nonneg _ _ _
  left ω' s' := by
    rw [sum_profile_relabel eT]
    simp only [Equiv.symm_apply_apply]
    rw [C.left, ← hP]
    simp
  right ω' t' := by
    rw [sum_profile_relabel eS]
    simp only [Equiv.symm_apply_apply]
    rw [C.right, ← hQ]
    simp

/-- Relabelling does not increase simulation errors. -/
theorem simError_relabel_le
    (hP : ∀ ω s, P'.weight (eΩ ω) (fun i ↦ eS i (s i)) = P.weight ω s)
    (hQ : ∀ ω t, Q'.weight (eΩ ω) (fun i ↦ eT i (t i)) = Q.weight ω t)
    (C : Coupling P Q) (i : I) (g : S i → Law (T i)) :
    simError (relabelCoupling P Q P' Q' eΩ eS eT hP hQ C) i
      (fun r ↦ push (g ((eS i).symm r)) (eT i)) ≤ simError C i g := by
  let F : (Ω × Profile S) × T i → (Ω' × Profile S') × T' i :=
    fun y ↦ ((eΩ y.1.1, fun j ↦ eS j (y.1.2 j)), eT i y.2)
  have hact : actual (relabelCoupling P Q P' Q' eΩ eS eT hP hQ C) (fun t ↦ t i) =
      push (actual C (fun t ↦ t i)) F := by
    apply law_ext; intro v
    rw [avg_actual, avg_push, avg_actual]
    simp only [avg, joint, Fintype.sum_prod_type]
    rw [sum_relabel eΩ eS]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [sum_profile_relabel eT]
    simp [relabelCoupling, F]
  have hsim : simulated P' (fun s ↦ s i) (fun r ↦ push (g ((eS i).symm r)) (eT i)) =
      push (simulated P (fun s ↦ s i) g) F := by
    apply law_ext; intro v
    rw [avg_simulated, avg_push, avg_simulated]
    simp only [avg, infoLaw, Fintype.sum_prod_type]
    rw [sum_relabel eΩ eS]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hP]
    congr 1
    have := avg_push (g ((eS i).symm (eS i (s i)))) (eT i)
      (fun z ↦ v ((eΩ ω, fun j ↦ eS j (s j)), z))
    simp only [avg] at this
    rw [this]
    simp [F]
  change Rows.distance _ _ ≤ Rows.distance _ _
  rw [rows_eq_dist, rows_eq_dist, hact, hsim]
  exact dist_push_le _ _ _

/-- **Relabelling invariance (one direction).** -/
theorem eta_le_of_relabel [Nonempty I] [∀ i, Nonempty (T i)] (hprior : P.prior = Q.prior)
    (hP : ∀ ω s, P'.weight (eΩ ω) (fun i ↦ eS i (s i)) = P.weight ω s)
    (hQ : ∀ ω t, Q'.weight (eΩ ω) (fun i ↦ eT i (t i)) = Q.weight ω t) :
    eta P' Q' ≤ eta P Q := by
  have hne := Comparison.free_nonempty P Q (fun i s ↦ s i) (fun i t ↦ t i) (fun _ ↦ uniform)
    (independentCoupling P Q hprior uniform)
  refine le_csInf hne ?_
  rintro b ⟨hb, C, g, hg⟩
  exact eta_le_feasible _ _ hb (relabelCoupling P Q P' Q' eΩ eS eT hP hQ C)
    (fun i r ↦ push (g i ((eS i).symm r)) (eT i))
    (fun i ↦ (simError_relabel_le P Q P' Q' eΩ eS eT hP hQ C i (g i)).trans (hg i))

theorem prior_relabel (hP : ∀ ω s, P'.weight (eΩ ω) (fun i ↦ eS i (s i)) = P.weight ω s)
    (ω : Ω) : P'.prior (eΩ ω) = P.prior ω := by
  unfold Information.prior mass
  rw [sum_profile_relabel eS]
  simp only [hP]

/-- **Relabelling invariance.** Relabelling states and signals by bijections does not change the
costs. -/
theorem eta_relabel [Nonempty I] [∀ i, Nonempty (T i)] [∀ i, Nonempty (T' i)] (hprior : P.prior = Q.prior)
    (hP : ∀ ω s, P'.weight (eΩ ω) (fun i ↦ eS i (s i)) = P.weight ω s)
    (hQ : ∀ ω t, Q'.weight (eΩ ω) (fun i ↦ eT i (t i)) = Q.weight ω t) :
    eta P' Q' = eta P Q := by
  have hP' : ∀ ω' s', P.weight (eΩ.symm ω') (fun i ↦ (eS i).symm (s' i)) = P'.weight ω' s' := by
    intro ω' s'; rw [← hP]; simp
  have hQ' : ∀ ω' t', Q.weight (eΩ.symm ω') (fun i ↦ (eT i).symm (t' i)) = Q'.weight ω' t' := by
    intro ω' t'; rw [← hQ]; simp
  have hprior' : P'.prior = Q'.prior := by
    funext ω'
    obtain ⟨ω, rfl⟩ := eΩ.surjective ω'
    rw [prior_relabel P P' eΩ eS hP, prior_relabel Q Q' eΩ eT hQ, hprior]
  exact le_antisymm (eta_le_of_relabel P Q P' Q' eΩ eS eT hprior hP hQ)
    (eta_le_of_relabel P' Q' P Q eΩ.symm (fun i ↦ (eS i).symm) (fun i ↦ (eT i).symm) hprior'
      hP' hQ')

theorem cost_relabel [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    [∀ i, Nonempty (S' i)] [∀ i, Nonempty (T' i)] (hprior : P.prior = Q.prior)
    (hP : ∀ ω s, P'.weight (eΩ ω) (fun i ↦ eS i (s i)) = P.weight ω s)
    (hQ : ∀ ω t, Q'.weight (eΩ ω) (fun i ↦ eT i (t i)) = Q.weight ω t) :
    cost P' Q' = cost P Q := by
  have hprior' : P'.prior = Q'.prior := by
    funext ω'
    obtain ⟨ω, rfl⟩ := eΩ.surjective ω'
    rw [prior_relabel P P' eΩ eS hP, prior_relabel Q Q' eΩ eT hQ, hprior]
  unfold cost
  rw [operational_eq_statistical P Q hprior, operational_eq_statistical P' Q' hprior']
  exact eta_relabel P Q P' Q' eΩ eS eT hprior hP hQ

end Relabel

section Product
variable {I W₁ W₂ : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype W₁] [Fintype W₂]
  {S₁ S₂ T₁ T₂ : I → Type} [∀ i, Fintype (S₁ i)] [∀ i, Fintype (S₂ i)]
  [∀ i, Fintype (T₁ i)] [∀ i, Fintype (T₂ i)] [∀ i, Nonempty (S₁ i)] [∀ i, Nonempty (S₂ i)]
  [∀ i, Nonempty (T₁ i)] [∀ i, Nonempty (T₂ i)]

/-- **Lemma 2.5, two factors** (from QIS `operational_product_bounds`), in our notation:
`max {R(μ,ν), R(μ',ν')} ≤ R(μ ⊗ μ', ν ⊗ ν') ≤ 1 - (1 - R(μ,ν))(1 - R(μ',ν'))`. -/
theorem cost_product_bounds (P₁ : Information W₁ (Profile S₁)) (Q₁ : Information W₁ (Profile T₁))
    (P₂ : Information W₂ (Profile S₂)) (Q₂ : Information W₂ (Profile T₂))
    (h₁ : P₁.prior = Q₁.prior) (h₂ : P₂.prior = Q₂.prior) :
    max (cost P₁ Q₁) (cost P₂ Q₂) ≤ cost (productInfo P₁ P₂) (productInfo Q₁ Q₂) ∧
      cost (productInfo P₁ P₂) (productInfo Q₁ Q₂) ≤ 1 - (1 - cost P₁ Q₁) * (1 - cost P₂ Q₂) :=
  operational_product_bounds P₁ Q₁ P₂ Q₂ h₁ h₂

omit [Nonempty I] [∀ i, Nonempty (S₁ i)] [∀ i, Nonempty (S₂ i)] [∀ i, Nonempty (T₁ i)]
  [∀ i, Nonempty (T₂ i)] [∀ i, Fintype (T₁ i)] [∀ i, Fintype (T₂ i)] in
/-- The weight of the product structure. -/
theorem productInfo_weight (P₁ : Information W₁ (Profile S₁)) (P₂ : Information W₂ (Profile S₂))
    (w : W₁ × W₂) (s : (i : I) → S₁ i × S₂ i) :
    (productInfo P₁ P₂).weight w s =
      P₁.weight w.1 (fun i ↦ (s i).1) * P₂.weight w.2 (fun i ↦ (s i).2) := by
  classical
  change pushWeight (pair (infoLaw P₁) (infoLaw P₂)).weight _ (w, s) = _
  unfold pushWeight
  have key : ∀ x : (W₁ × Profile S₁) × (W₂ × Profile S₂),
      pack (profiles S₁ S₂) x.1 x.2 = (w, s) ↔
        x = ((w.1, fun i ↦ (s i).1), (w.2, fun i ↦ (s i).2)) := by
    rintro ⟨⟨a, sa⟩, ⟨b, sb⟩⟩
    constructor
    · intro hc
      have h1 := congrArg (fun p ↦ p.1) hc
      have h2 := congrArg (fun p ↦ profiles S₁ S₂ p.2) hc
      simp only [pack, Equiv.apply_symm_apply] at h1 h2
      rw [← h1, show sa = (profiles S₁ S₂ s).1 by rw [← h2],
        show sb = (profiles S₁ S₂ s).2 by rw [← h2]]
      rfl
    · intro hc
      simp only [Prod.mk.injEq] at hc
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
      subst h1 h2 h3 h4
      rfl
  rw [Fintype.sum_eq_single ((w.1, fun i ↦ (s i).1), (w.2, fun i ↦ (s i).2))]
  · split_ifs with hc
    · rfl
    · exact absurd ((key _).mpr rfl) hc
  · intro x hx
    split_ifs with hc
    · exact absurd ((key x).mp hc) hx
    · rfl

end Product

section Markets
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, Nonempty (S i)]
  [∀ i, Nonempty (T i)]

/-- Split off the first market. -/
def consEquiv (X : Type) (n : ℕ) : (Fin (n + 1) → X) ≃ X × (Fin n → X) where
  toFun θ := (θ 0, Fin.tail θ)
  invFun p := Fin.cons p.1 p.2
  left_inv θ := Fin.cons_self_tail θ
  right_inv p := by simp

omit [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] [∀ i, Fintype (T i)] in
theorem power_succ_weight (P : Information Ω (Profile S)) (n : ℕ) (θ : Fin (n + 1) → Ω)
    (s : Profile (fun i ↦ Fin (n + 1) → S i)) :
    (productInfo P (power P n)).weight (consEquiv Ω n θ) (fun i ↦ consEquiv (S i) n (s i)) =
      (power P (n + 1)).weight θ s := by
  rw [productInfo_weight]
  simp only [power, Fin.prod_univ_succ]
  rfl

omit [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] [∀ i, Fintype (T i)] in
theorem power_one_weight (P : Information Ω (Profile S)) (θ : Fin 1 → Ω)
    (s : Profile (fun i ↦ Fin 1 → S i)) :
    P.weight (Equiv.funUnique (Fin 1) Ω θ) (fun i ↦ Equiv.funUnique (Fin 1) (S i) (s i)) =
      (power P 1).weight θ s := by
  simp only [power, Fin.prod_univ_one]
  rfl

theorem productInfo_prior {S₁ S₂ : I → Type} [∀ i, Fintype (S₁ i)] [∀ i, Fintype (S₂ i)]
    {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
    (P₁ : Information W₁ (Profile S₁)) (P₂ : Information W₂ (Profile S₂)) (w : W₁ × W₂) :
    (productInfo P₁ P₂).prior w = P₁.prior w.1 * P₂.prior w.2 := by
  unfold Information.prior mass
  simp only [productInfo_weight]
  rw [Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (profiles S₁ S₂) _ _ (fun _ ↦ rfl)

/-- `R_1 = R(μ, ν)`. -/
theorem marketCost_one (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) : marketCost P Q 1 = cost P Q :=
  (cost_relabel (power P 1) (power Q 1) P Q (Equiv.funUnique (Fin 1) Ω)
    (fun i ↦ Equiv.funUnique (Fin 1) (S i)) (fun i ↦ Equiv.funUnique (Fin 1) (T i))
    (power_prior_eq hprior 1) (power_one_weight P) (power_one_weight Q)).symm

/-- `μ^{⊗(n+1)}` is `μ ⊗ μ^{⊗ n}` up to relabelling, so `R_{n+1} = R(μ ⊗ μ^{⊗n}, ν ⊗ ν^{⊗n})`. -/
theorem marketCost_succ_eq (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) (n : ℕ) :
    marketCost P Q (n + 1) = cost (productInfo P (power P n)) (productInfo Q (power Q n)) :=
  (cost_relabel (power P (n + 1)) (power Q (n + 1)) (productInfo P (power P n))
    (productInfo Q (power Q n)) (consEquiv Ω n) (fun i ↦ consEquiv (S i) n)
    (fun i ↦ consEquiv (T i) n) (power_prior_eq hprior (n + 1)) (power_succ_weight P n)
    (power_succ_weight Q n)).symm

theorem cost_nonneg_le_one (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) : 0 ≤ cost P Q ∧ cost P Q ≤ 1 := by
  unfold cost
  rw [operational_eq_statistical P Q hprior]
  exact ⟨eta_nonneg _ _ (independentCoupling P Q hprior uniform) (fun _ ↦ uniform),
    eta_le_one _ _ (independentCoupling P Q hprior uniform) (fun _ ↦ uniform)⟩

/-- **Lemma 2.5 for blocks.** `max {R_1, R_n} ≤ R_{n+1} ≤ 1 - (1 - R_1)(1 - R_n)`, where
`R_1 = R(μ, ν)` (`marketCost_one`). -/
theorem marketCost_succ_bounds (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) (n : ℕ) :
    max (cost P Q) (marketCost P Q n) ≤ marketCost P Q (n + 1) ∧
      marketCost P Q (n + 1) ≤ 1 - (1 - cost P Q) * (1 - marketCost P Q n) := by
  rw [marketCost_succ_eq P Q hprior n]
  exact cost_product_bounds P Q (power P n) (power Q n) hprior (power_prior_eq hprior n)

/-- **Lemma 2.5.** `R_n` is nondecreasing in `n`. -/
theorem marketCost_mono (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) : Monotone (marketCost P Q) :=
  monotone_nat_of_le_succ fun n ↦
    (le_max_right _ _).trans (marketCost_succ_bounds P Q hprior n).1

/-- **Lemma 2.5.** `R_n ≤ 1 - (1 - R_1)^n` for every `n ≥ 1`. -/
theorem marketCost_le_one_sub_pow (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) {n : ℕ} (hn : 1 ≤ n) :
    marketCost P Q n ≤ 1 - (1 - marketCost P Q 1) ^ n := by
  rw [marketCost_one P Q hprior]
  have hc := cost_nonneg_le_one P Q hprior
  induction n, hn using Nat.le_induction with
  | base => rw [marketCost_one P Q hprior]; ring_nf; rfl
  | succ m hm ih =>
    have h := (marketCost_succ_bounds P Q hprior m).2
    have h1 : 0 ≤ 1 - cost P Q := by linarith [hc.2]
    have h2 : (1 - cost P Q) ^ m ≤ 1 - marketCost P Q m := by linarith
    calc marketCost P Q (m + 1) ≤ 1 - (1 - cost P Q) * (1 - marketCost P Q m) := h
      _ ≤ 1 - (1 - cost P Q) * (1 - cost P Q) ^ m := by nlinarith
      _ = 1 - (1 - cost P Q) ^ (m + 1) := by ring

end Markets

section Remarks
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
  {S T U : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, Fintype (U i)]
  [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)] [∀ i, Nonempty (U i)]

/-- **Remark 2.4(a).** `R(μ, ν) = 0` iff the grand coalition is compatible, i.e. `μ` is
individually sufficient for `ν` (one coupling and private kernels with all errors zero). -/
theorem cost_eq_zero_iff (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (hprior : P.prior = Q.prior) : cost P Q = 0 ↔ Compatible P Q univ := by
  unfold cost
  rw [operational_eq_statistical P Q hprior]
  constructor
  · intro h0
    obtain ⟨C, g, hg⟩ := optimal_rows (fun i (s : Profile S) ↦ s i) (fun i (t : Profile T) ↦ t i)
      (independentCoupling P Q hprior uniform) (fun _ ↦ uniform)
    refine ⟨C, g, fun i _ ↦ le_antisymm ?_ (distance_nonneg _ _)⟩
    have := hg i
    rw [h0] at this
    exact this
  · rintro ⟨C, g, hg⟩
    exact le_antisymm (eta_le_feasible _ _ le_rfl C g fun i ↦ (hg i (mem_univ i)).le)
      (eta_nonneg _ _ C (fun _ ↦ uniform))

/-- **Remark 2.4(c).** The directed triangle inequality `R(μ, ξ) ≤ R(μ, ν) + R(ν, ξ)` (QIS
`operational_triangle`). -/
theorem cost_triangle (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (H : Information Ω (Profile U)) (h₁ : P.prior = Q.prior) (h₂ : Q.prior = H.prior) :
    cost P H ≤ cost P Q + cost Q H :=
  operational_triangle P Q H h₁ h₂

end Remarks
end PrivateForecast
end
