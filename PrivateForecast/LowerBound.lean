module

public import PrivateForecast.Tails

/-!
# Lower bound of the independent-market limit (Theorem 3.2, lower half)

Fix a coupling `Γ` of `μ^{⊗n}` and `ν^{⊗n}` and block kernels `G_i`. Let `q̂` be the empirical
law of the market-level triples and define the random group
`Ĵ = {i : B_i(q̂) ≤ ξ}` if `A(q̂) ≤ ξ`, and `Ĵ = ∅` otherwise. By `exists_threshold`, `Ĵ` is
always compatible, so its law is a lottery over compatible groups and some player `i` lies in
`Ĵ` with probability at most `β`. The tail bounds and the event-transfer lemma then give
`e_i(Γ, G_i) ≥ L - C e^{-cn}`.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

section Union
theorem one_le_sum₂ {α β : Type} [Fintype α] [Fintype β] (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] (h : ∃ a b, p a b) :
    (1 : ℝ) ≤ ∑ a, ∑ b, if p a b then 1 else 0 := by
  obtain ⟨a, b, hab⟩ := h
  calc (1 : ℝ) = if p a b then 1 else 0 := by rw [ite_eq_left hab]
    _ ≤ ∑ b, if p a b then 1 else 0 :=
        single_le_sum (f := fun b ↦ if p a b then (1 : ℝ) else 0)
          (fun b _ ↦ by split <;> norm_num) (mem_univ b)
    _ ≤ ∑ a, ∑ b, if p a b then 1 else 0 :=
        single_le_sum (f := fun a ↦ ∑ b, if p a b then (1 : ℝ) else 0)
          (fun a _ ↦ sum_nonneg fun b _ ↦ by split <;> norm_num) (mem_univ a)

theorem one_le_sum₃ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : α → β → γ → Prop) [∀ a b c, Decidable (p a b c)] (h : ∃ a b c, p a b c) :
    (1 : ℝ) ≤ ∑ a, ∑ b, ∑ c, if p a b c then 1 else 0 := by
  obtain ⟨a, b, c, habc⟩ := h
  refine (one_le_sum₂ (fun b c ↦ p a b c) ⟨b, c, habc⟩).trans ?_
  exact single_le_sum (f := fun a ↦ ∑ b, ∑ c, if p a b c then (1 : ℝ) else 0)
    (fun a _ ↦ sum_nonneg fun b _ ↦ sum_nonneg fun c _ ↦ by split <;> norm_num) (mem_univ a)

theorem sum₂_ind_nonneg {α β : Type} [Fintype α] [Fintype β] (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] : (0 : ℝ) ≤ ∑ a, ∑ b, if p a b then 1 else 0 :=
  sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ by split <;> norm_num
theorem sum_swap22 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d =
      ∑ x : α × β, ∑ y : γ × δ, F x.1 x.2 y.1 y.2 := by simp only [Fintype.sum_prod_type]
  have h2 : ∑ c, ∑ d, ∑ a, ∑ b, F a b c d =
      ∑ y : γ × δ, ∑ x : α × β, F x.1 x.2 y.1 y.2 := by simp only [Fintype.sum_prod_type]
  rw [h1, h2, Finset.sum_comm]

theorem sum_swap33 {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] [Fintype ζ] (F : α → β → γ → δ → ε → ζ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f =
      ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, ∑ c, F a b c d e f := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f =
      ∑ x : α × β × γ, ∑ y : δ × ε × ζ, F x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 := by
    simp only [Fintype.sum_prod_type]
  have h2 : ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, ∑ c, F a b c d e f =
      ∑ y : δ × ε × ζ, ∑ x : α × β × γ, F x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2, Finset.sum_comm]
end Union

section Lower
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

theorem coupling_total {Ω' S' T' : Type} [Fintype Ω'] [Fintype S'] [Fintype T']
    {P' : Information Ω' S'} {Q' : Information Ω' T'} (C : Coupling P' Q') :
    ∑ ω, ∑ s, ∑ t, C.weight ω s t = 1 := by
  simp_rw [C.left]; exact P'.total

/-- Every lottery leaves some player covered with probability at most `β`. -/
theorem exists_cover_le [Nonempty I] {𝒞 : Finset I → Prop} (lot : Lottery 𝒞) :
    ∃ i, lot.cover i ≤ coverValue 𝒞 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image univ lot.cover univ_nonempty
  exact ⟨i, le_coverValue lot fun j ↦ hi j (mem_univ j)⟩

/-- **Core of the lower bound.** For every coupling and block kernels some player has error at
least `L - 2·cellCount·exp(-ξ² n / 2)`. -/
theorem exists_large_error [Nonempty I] [∀ i, Nonempty (T i)] {ξ : ℝ} (hξ : 0 < ξ)
    (hthr : ∀ J, ¬ Compatible P Q J → ∀ q ∈ simplex Ω S T, GoodA P Q ξ q →
      ¬ ∀ i ∈ J, GoodB P ξ q i)
    (hprior : P.prior = Q.prior) {n : ℕ} (hn : 0 < n) (Γ : Coupling (power P n) (power Q n))
    (G : (i : I) → (Fin n → S i) → Law (Fin n → T i)) :
    ∃ i, limitValue P Q - 2 * cellCount Ω S T * Real.exp (-(ξ ^ 2 / 2) * n) ≤
      simError Γ i (G i) := by
  classical
  set e := Real.exp (-(ξ ^ 2 / 2) * n)
  have he : 0 ≤ e := by positivity
  -- the random group
  let Jh : (Fin n → Ω) → Profile (fun i ↦ Fin n → S i) → Profile (fun i ↦ Fin n → T i) →
      Finset I := fun θ s t ↦
    if GoodA P Q ξ (emp θ s t) then univ.filter (fun i ↦ GoodB P ξ (emp θ s t) i) else ∅
  have hJh : ∀ θ s t, Compatible P Q (Jh θ s t) := by
    intro θ s t
    by_contra hc
    simp only [Jh] at hc
    split_ifs at hc with hA
    · exact hthr _ hc _ (emp_mem hn θ s t) hA (fun i hi ↦ (mem_filter.mp hi).2)
    · exact hc (compatible_empty P Q hprior)
  let lot : Lottery (Compatible P Q) :=
    { weight := fun J ↦ ∑ θ, ∑ s, ∑ t, Γ.weight θ s t * (if Jh θ s t = J then 1 else 0)
      nonneg := fun J ↦ sum_nonneg fun θ _ ↦ sum_nonneg fun s _ ↦ sum_nonneg fun t _ ↦
        mul_nonneg (Γ.nonneg _ _ _) (by split <;> norm_num)
      total := by
        rw [Finset.sum_comm]
        refine (sum_congr rfl fun θ _ ↦ ?_).trans (coupling_total Γ)
        rw [Finset.sum_comm]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.mul_sum]
        simp
      support := fun J hJ ↦ sum_eq_zero fun θ _ ↦ sum_eq_zero fun s _ ↦ sum_eq_zero fun t _ ↦ by
        have : Jh θ s t ≠ J := fun h ↦ hJ (h ▸ hJh θ s t)
        simp [this] }
  obtain ⟨i, hi⟩ := exists_cover_le lot
  refine ⟨i, ?_⟩
  have hcover : lot.cover i = ∑ θ, ∑ s, ∑ t, Γ.weight θ s t *
      (if i ∈ Jh θ s t then 1 else 0) := by
    unfold Lottery.cover
    simp only [lot]
    simp_rw [← Finset.sum_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter, Finset.sum_eq_single (Jh θ s t)]
    · simp
    · intro b _ hb
      have : ¬ (Jh θ s t = b) := fun h ↦ hb h.symm
      simp [this]
    · simp
  -- indicator bounds
  let indA : (Fin n → Ω) → Profile (fun i ↦ Fin n → S i) → Profile (fun i ↦ Fin n → T i) → ℝ :=
    fun θ s t ↦ if GoodA P Q ξ (emp θ s t) then 0 else 1
  let FB : (Fin n → Ω) → Profile (fun i ↦ Fin n → S i) → (Fin n → T i) → ℝ :=
    fun θ s z ↦ if ∀ ω a z₀, |devBblock P i θ s z ω a z₀| ≤ ξ then 0 else 1
  have hmiss : ∀ θ s t, (1 : ℝ) - (if i ∈ Jh θ s t then 1 else 0) ≤
      indA θ s t + FB θ s (t i) := by
    intro θ s t
    have hFB : FB θ s (t i) = if GoodB P ξ (emp θ s t) i then 0 else 1 := by
      simp only [FB, GoodB, devB_emp]
    rw [hFB]
    simp only [indA, Jh]
    by_cases hA : GoodA P Q ξ (emp θ s t) <;> by_cases hB : GoodB P ξ (emp θ s t) i <;>
      simp [hA, hB]
  -- marginal part
  let MS : (Fin n → Ω) → Profile (fun i ↦ Fin n → S i) → ℝ := fun θ s ↦
    ∑ ω, ∑ a, if ξ < |(1 / n : ℝ) * ∑ k, ((if θ k = ω ∧ market s k = a then 1 else 0) -
      P.weight ω a)| then 1 else 0
  let MT : (Fin n → Ω) → Profile (fun i ↦ Fin n → T i) → ℝ := fun θ t ↦
    ∑ ω, ∑ b, if ξ < |(1 / n : ℝ) * ∑ k, ((if θ k = ω ∧ market t k = b then 1 else 0) -
      Q.weight ω b)| then 1 else 0
  have hpt : ∀ θ s t, indA θ s t ≤ MS θ s + MT θ t := by
    intro θ s t
    have h0S := sum₂_ind_nonneg (fun ω a ↦ ξ < |(1 / n : ℝ) * ∑ k,
      ((if θ k = ω ∧ market s k = a then 1 else 0) - P.weight ω a)|)
    have h0T := sum₂_ind_nonneg (fun ω b ↦ ξ < |(1 / n : ℝ) * ∑ k,
      ((if θ k = ω ∧ market t k = b then 1 else 0) - Q.weight ω b)|)
    simp only [MS, MT]
    by_cases hG : GoodA P Q ξ (emp θ s t)
    · simp only [indA, ite_eq_left hG]; linarith
    · simp only [indA, ite_eq_right hG]
      rcases not_and_or.mp hG with h1 | h2
      · push Not at h1
        obtain ⟨ω, a, h⟩ := h1
        rw [devS_emp P hn] at h
        have := one_le_sum₂ (fun ω a ↦ ξ < |(1 / n : ℝ) * ∑ k,
          ((if θ k = ω ∧ market s k = a then 1 else 0) - P.weight ω a)|) ⟨ω, a, h⟩
        linarith
      · push Not at h2
        obtain ⟨ω, b, h⟩ := h2
        rw [devT_emp Q hn] at h
        have := one_le_sum₂ (fun ω b ↦ ξ < |(1 / n : ℝ) * ∑ k,
          ((if θ k = ω ∧ market t k = b then 1 else 0) - Q.weight ω b)|) ⟨ω, b, h⟩
        linarith
  have hMS : ∑ θ, ∑ s, (power P n).weight θ s * MS θ s ≤
      Fintype.card Ω * Fintype.card (Profile S) * (2 * e) := by
    have hexp : ∀ θ s, (power P n).weight θ s * MS θ s = ∑ ω, ∑ a,
        (power P n).weight θ s * (if ξ < |(1 / n : ℝ) * ∑ k,
          ((if θ k = ω ∧ market s k = a then 1 else 0) - P.weight ω a)| then 1 else 0) := by
      intro θ s
      simp only [MS]
      rw [Finset.mul_sum]
      exact sum_congr rfl fun ω _ ↦ Finset.mul_sum _ _ _
    simp only [hexp]
    rw [sum_swap22]
    calc _ ≤ ∑ _ω : Ω, ∑ _a : Profile S, 2 * e :=
          sum_le_sum fun ω _ ↦ sum_le_sum fun a _ ↦ marginal_tail P hn ω a hξ.le
      _ = _ := by simp [sum_const]; ring
  have hMT : ∑ θ, ∑ t, (power Q n).weight θ t * MT θ t ≤
      Fintype.card Ω * Fintype.card (Profile T) * (2 * e) := by
    have hexp : ∀ θ t, (power Q n).weight θ t * MT θ t = ∑ ω, ∑ b,
        (power Q n).weight θ t * (if ξ < |(1 / n : ℝ) * ∑ k,
          ((if θ k = ω ∧ market t k = b then 1 else 0) - Q.weight ω b)| then 1 else 0) := by
      intro θ t
      simp only [MT]
      rw [Finset.mul_sum]
      exact sum_congr rfl fun ω _ ↦ Finset.mul_sum _ _ _
    simp only [hexp]
    rw [sum_swap22]
    calc _ ≤ ∑ _ω : Ω, ∑ _b : Profile T, 2 * e :=
          sum_le_sum fun ω _ ↦ sum_le_sum fun b _ ↦ marginal_tail Q hn ω b hξ.le
      _ = _ := by simp [sum_const]; ring
  have hA : ∑ θ, ∑ s, ∑ t, Γ.weight θ s t * indA θ s t ≤
      Fintype.card Ω * Fintype.card (Profile S) * (2 * e) +
        Fintype.card Ω * Fintype.card (Profile T) * (2 * e) := by
    calc ∑ θ, ∑ s, ∑ t, Γ.weight θ s t * indA θ s t
        ≤ ∑ θ, ∑ s, ∑ t, Γ.weight θ s t * (MS θ s + MT θ t) :=
          sum_le_sum fun θ _ ↦ sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left (hpt θ s t) (Γ.nonneg _ _ _)
      _ = (∑ θ, ∑ s, (power P n).weight θ s * MS θ s) +
            ∑ θ, ∑ t, (power Q n).weight θ t * MT θ t := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          · refine sum_congr rfl fun θ _ ↦ sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.sum_mul, Γ.left]
          · refine sum_congr rfl fun θ _ ↦ ?_
            rw [Finset.sum_comm]
            refine sum_congr rfl fun t _ ↦ ?_
            rw [← Finset.sum_mul, Γ.right]
      _ ≤ _ := add_le_add hMS hMT
  -- simulation part
  have hFB0 : ∀ θ s z, 0 ≤ FB θ s z := fun θ s z ↦ by simp only [FB]; split <;> norm_num
  have hFB1 : ∀ θ s z, FB θ s z ≤ 1 := fun θ s z ↦ by simp only [FB]; split <;> norm_num
  have htr := event_le_simulated Γ (fun s ↦ s i) (fun t ↦ t i) (G i) FB hFB0 hFB1
  have hFBpt : ∀ θ s z, FB θ s z ≤ ∑ ω, ∑ a, ∑ z₀,
      if ξ < |devBblock P i θ s z ω a z₀| then 1 else 0 := by
    intro θ s z
    by_cases hG : ∀ ω a z₀, |devBblock P i θ s z ω a z₀| ≤ ξ
    · simp only [FB, ite_eq_left hG]
      exact sum_nonneg fun ω _ ↦ sum_nonneg fun a _ ↦ sum_nonneg fun z₀ _ ↦ by
        split <;> norm_num
    · simp only [FB, ite_eq_right hG]
      push Not at hG
      exact one_le_sum₃ (fun ω a z₀ ↦ ξ < |devBblock P i θ s z ω a z₀|) hG
  have hB : ∑ θ, ∑ s, ∑ z, (power P n).weight θ s * G i (s i) z * FB θ s z ≤
      Fintype.card Ω * Fintype.card (Profile S) * Fintype.card (T i) * (2 * e) := by
    calc ∑ θ, ∑ s, ∑ z, (power P n).weight θ s * G i (s i) z * FB θ s z
        ≤ ∑ θ, ∑ s, ∑ z, ∑ ω, ∑ a, ∑ z₀, (power P n).weight θ s * G i (s i) z *
            (if ξ < |devBblock P i θ s z ω a z₀| then 1 else 0) := by
          refine sum_le_sum fun θ _ ↦ sum_le_sum fun s _ ↦ sum_le_sum fun z _ ↦ ?_
          simp only [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hFBpt θ s z)
            (mul_nonneg ((power P n).nonneg _ _) ((G i (s i)).nonneg z))
      _ = ∑ ω, ∑ a, ∑ z₀, ∑ θ, ∑ s, ∑ z, (power P n).weight θ s * G i (s i) z *
            (if ξ < |devBblock P i θ s z ω a z₀| then 1 else 0) := sum_swap33 _
      _ ≤ ∑ _ω : Ω, ∑ _a : Profile S, ∑ _z₀ : T i, 2 * e :=
          sum_le_sum fun ω _ ↦ sum_le_sum fun a _ ↦ sum_le_sum fun z₀ _ ↦
            simulated_tail P hn i (G i) ω a z₀ hξ.le
      _ = _ := by simp [sum_const]; ring
  -- assemble
  have hmissSum : 1 - lot.cover i ≤ ∑ θ, ∑ s, ∑ t, Γ.weight θ s t * indA θ s t +
      ∑ θ, ∑ s, ∑ t, Γ.weight θ s t * FB θ s (t i) := by
    rw [hcover]
    conv_lhs => arg 1; rw [← coupling_total Γ]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine sum_le_sum fun θ _ ↦ sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦ ?_
    have := mul_le_mul_of_nonneg_left (hmiss θ s t) (Γ.nonneg θ s t)
    rw [mul_sub, mul_add, mul_one] at this
    linarith
  have hcard : (Fintype.card Ω * Fintype.card (Profile S) * Fintype.card (T i) : ℝ) ≤
      ∑ j, (Fintype.card Ω * Fintype.card (Profile S) * Fintype.card (T j) : ℝ) :=
    single_le_sum (f := fun j ↦ (Fintype.card Ω * Fintype.card (Profile S) *
      Fintype.card (T j) : ℝ)) (fun j _ ↦ by positivity) (mem_univ i)
  have hsim : simError Γ i (G i) = Rows.distance (Γ.rows (fun s ↦ s i) (fun t ↦ t i)) (G i) :=
    rfl
  have hcc : (cellCount Ω S T : ℝ) = Fintype.card Ω * Fintype.card (Profile S) +
      Fintype.card Ω * Fintype.card (Profile T) +
      ∑ j, (Fintype.card Ω * Fintype.card (Profile S) * Fintype.card (T j) : ℝ) := by
    unfold cellCount; push_cast; ring
  unfold limitValue
  rw [hsim, hcc]
  have hprod : (Fintype.card Ω * Fintype.card (Profile S) * Fintype.card (T i) : ℝ) * e ≤
      (∑ j, (Fintype.card Ω * Fintype.card (Profile S) * Fintype.card (T j) : ℝ)) * e :=
    mul_le_mul_of_nonneg_right hcard he
  nlinarith [htr, hB, hA, hmissSum, hi, hprod]

end Lower
end PrivateForecast
end
