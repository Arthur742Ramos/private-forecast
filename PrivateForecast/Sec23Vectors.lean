module

public import PrivateForecast.Limit
public import PrivateForecast.UpperBound

/-!
# Remark 3.4(b): achievable error vectors

Call `v : I → ℝ` *achievable with `n` markets* (`Achievable P Q n v`) if some coupling of
`μ^{⊗n}`, `ν^{⊗n}` and block kernels give `e_i ≤ v_i` for every player. The upward closure of the
convex hull of the vectors `(1{i ∉ J})_i`, `J ∈ 𝒞`, is the set of `v` with
`∑_i w_i v_i ≥ min_{J ∈ 𝒞} ∑_i w_i 1{i ∉ J}` for every weight vector `w ≥ 0`; its points
`(λ{J ∌ i})_i`, `λ ∈ Δ(𝒞)`, are the convex combinations. We prove:

* `achievable_of_lottery` (inner approximation): for every lottery `λ` on `𝒞` and every `n`,
  the vector `(λ{J ∌ i} (1 - |T_i|^{-n}))_i` is achievable (hence also
  `(λ{J ∌ i} (1 - K^{-n}))_i`, `achievable_of_lottery_maxCard`, and everything above it,
  `Achievable.mono`).
* `achievable_halfspace` (outer approximation): there are `c, C > 0` such that for every `n ≥ 1`,
  every achievable `v` and every weight vector `w ≥ 0` with `∑ w = 1`, some compatible `J`
  satisfies `∑_i w_i 1{i ∉ J} ≤ ∑_i w_i v_i + C e^{-cn}`, i.e.
  `∑_i w_i v_i ≥ min_{J ∈ 𝒞} ∑_i w_i 1{i ∉ J} - C e^{-cn}`.

The second statement is the weighted version of the lower bound of Theorem 3.2 (taking `w` a
point mass recovers nothing new; the scalar bound is the case of the worst player). It rests on
`exists_lottery_miss_le`: the law of the random group `Ĵ` of the lower-bound proof is a lottery on
`𝒞` that misses every player `i` with probability at most `e_i + C e^{-cn}`.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

section Lower
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)]
  (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))

/-- **Lottery of the lower-bound proof.** For every coupling and block kernels, the law of the
random compatible group `Ĵ` misses each player `i` with probability at most
`e_i(Γ, G_i) + 2 · cellCount · exp(-ξ² n / 2)`. (A per-player form of `exists_large_error`.) -/
theorem exists_lottery_miss_le [∀ i, Nonempty (T i)] {ξ : ℝ} (hξ : 0 < ξ)
    (hthr : ∀ J, ¬ Compatible P Q J → ∀ q ∈ simplex Ω S T, GoodA P Q ξ q →
      ¬ ∀ i ∈ J, GoodB P ξ q i)
    (hprior : P.prior = Q.prior) {n : ℕ} (hn : 0 < n) (Γ : Coupling (power P n) (power Q n))
    (G : (i : I) → (Fin n → S i) → Law (Fin n → T i)) :
    ∃ lot : Lottery (Compatible P Q), ∀ i, 1 - lot.cover i ≤
      simError Γ i (G i) + 2 * cellCount Ω S T * Real.exp (-(ξ ^ 2 / 2) * n) := by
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
  refine ⟨lot, fun i ↦ ?_⟩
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
  rw [hsim, hcc]
  have hprod : (Fintype.card Ω * Fintype.card (Profile S) * Fintype.card (T i) : ℝ) * e ≤
      (∑ j, (Fintype.card Ω * Fintype.card (Profile S) * Fintype.card (T j) : ℝ)) * e :=
    mul_le_mul_of_nonneg_right hcard he
  nlinarith [htr, hB, hA, hmissSum, hprod]

end Lower

section Vectors
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

/-- `v` is achievable with `n` markets. -/
def Achievable (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (n : ℕ)
    (v : I → ℝ) : Prop :=
  ∃ C : Coupling (power P n) (power Q n), ∃ G : (i : I) → (Fin n → S i) → Law (Fin n → T i),
    ∀ i, simError C i (G i) ≤ v i

theorem Achievable.mono {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)} {n : ℕ}
    {v v' : I → ℝ} (h : Achievable P Q n v) (hv : ∀ i, v i ≤ v' i) : Achievable P Q n v' := by
  obtain ⟨C, G, hCG⟩ := h
  exact ⟨C, G, fun i ↦ (hCG i).trans (hv i)⟩

/-- `1 - λ{J ∋ i} = λ{J ∌ i}`. -/
theorem one_sub_cover {𝒞 : Finset I → Prop} (lot : Lottery 𝒞) (i : I) :
    1 - lot.cover i = ∑ J, if i ∉ J then lot.weight J else 0 := by
  rw [← lot.total, Lottery.cover, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun J _ ↦ by by_cases h : i ∈ J <;> simp [h]

/-- **Remark 3.4(b), inner approximation.** -/
theorem achievable_of_lottery [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior)
    (lot : Lottery (Compatible P Q)) (n : ℕ) :
    Achievable P Q n fun i ↦
      (∑ J, if i ∉ J then lot.weight J else 0) * (1 - 1 / (Fintype.card (T i) : ℝ) ^ n) := by
  obtain ⟨C, G, h⟩ := exists_power_witness P Q hprior lot n
  exact ⟨C, G, fun i ↦ by
    show _ ≤ (∑ J, if i ∉ J then lot.weight J else 0) * _
    rw [← one_sub_cover]; exact h i⟩

theorem achievable_of_lottery_maxCard [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior)
    (lot : Lottery (Compatible P Q)) (n : ℕ) :
    Achievable P Q n fun i ↦
      (∑ J, if i ∉ J then lot.weight J else 0) * (1 - 1 / (maxCard T : ℝ) ^ n) := by
  refine (achievable_of_lottery P Q hprior lot n).mono fun i ↦ ?_
  have hK : (Fintype.card (T i) : ℝ) ≤ maxCard T := by
    exact_mod_cast Finset.le_sup (f := fun i ↦ Fintype.card (T i)) (mem_univ i)
  have h0 : (0 : ℝ) < Fintype.card (T i) := by exact_mod_cast Fintype.card_pos
  have : 1 / (maxCard T : ℝ) ^ n ≤ 1 / (Fintype.card (T i) : ℝ) ^ n :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le hK n)
  have hm : 0 ≤ ∑ J, if i ∉ J then lot.weight J else 0 :=
    Finset.sum_nonneg fun J _ ↦ by split_ifs <;> first | exact lot.nonneg J | exact le_rfl
  exact mul_le_mul_of_nonneg_left (by linarith) hm

/-- Averaging: some group in the support of a lottery has weighted miss at most the lottery's
average weighted miss. -/
theorem exists_mem_miss_le {𝒞 : Finset I → Prop} (lot : Lottery 𝒞) (w : I → ℝ) :
    ∃ J, 𝒞 J ∧ (∑ i, w i * if i ∉ J then 1 else 0) ≤ ∑ i, w i * (1 - lot.cover i) := by
  classical
  set f : Finset I → ℝ := fun J ↦ ∑ i, w i * if i ∉ J then 1 else 0
  have havg : ∑ i, w i * (1 - lot.cover i) = ∑ J, lot.weight J * f J := by
    simp only [one_sub_cover, f, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  set a := ∑ i, w i * (1 - lot.cover i)
  let s := univ.filter fun J ↦ 0 < lot.weight J
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∑ J, lot.weight J = 0 := Finset.sum_eq_zero fun J _ ↦ by
      have hJ : J ∉ s := by rw [h]; simp
      simp only [s, mem_filter, mem_univ, true_and, not_lt] at hJ
      exact le_antisymm hJ (lot.nonneg J)
    rw [lot.total] at this
    exact one_ne_zero this
  have hsum : ∀ g : Finset I → ℝ, ∑ J ∈ s, lot.weight J * g J = ∑ J, lot.weight J * g J := by
    intro g
    rw [Finset.sum_filter_of_ne]
    intro J _ hJ
    by_contra h
    exact hJ (by rw [le_antisymm (not_lt.mp h) (lot.nonneg J), zero_mul])
  obtain ⟨J, hJs, hJ⟩ := Finset.exists_le_of_sum_le hs (f := fun J ↦ lot.weight J * f J)
    (g := fun J ↦ lot.weight J * a) (by
      rw [hsum, hsum, ← havg, ← Finset.sum_mul, lot.total, one_mul])
  have hpos : 0 < lot.weight J := (mem_filter.mp hJs).2
  refine ⟨J, ?_, le_of_mul_le_mul_left hJ hpos⟩
  by_contra hC
  exact hpos.ne' (lot.support J hC)

end Vectors

section Halfspace
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)]

/-- **Remark 3.4(b), outer approximation.** Up to an exponentially small term, every achievable
vector lies in every supporting half-space `{v | ∑ w_i v_i ≥ min_{J ∈ 𝒞} ∑ w_i 1{i ∉ J}}` of the
upward closure of the convex hull of `{(1{i ∉ J})_i : J ∈ 𝒞}`. -/
theorem achievable_halfspace [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior) :
    ∃ c > 0, ∃ K > 0, ∀ n : ℕ, 0 < n → ∀ v : I → ℝ, Achievable P Q n v →
      ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        ∃ J, Compatible P Q J ∧
          (∑ i, w i * if i ∉ J then 1 else 0) ≤ ∑ i, w i * v i + K * Real.exp (-c * n) := by
  obtain ⟨ξ, hξ, hthr⟩ := exists_threshold P Q hprior
  refine ⟨ξ ^ 2 / 2, by positivity, 2 * cellCount Ω S T + 1, by positivity,
    fun n hn v ⟨Γ, G, hv⟩ w hw0 hw1 ↦ ?_⟩
  obtain ⟨lot, hlot⟩ := exists_lottery_miss_le P Q hξ hthr hprior hn Γ G
  obtain ⟨J, hJ, hJw⟩ := exists_mem_miss_le lot w
  refine ⟨J, hJ, hJw.trans ?_⟩
  set e := Real.exp (-(ξ ^ 2 / 2) * n)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have h1 : ∑ i, w i * (1 - lot.cover i) ≤ ∑ i, w i * (v i + 2 * cellCount Ω S T * e) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      ((hlot i).trans (by linarith [hv i])) (hw0 i)
  have h2 : ∑ i, w i * (v i + 2 * cellCount Ω S T * e) =
      ∑ i, w i * v i + 2 * cellCount Ω S T * e := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  have h3 : (0 : ℝ) ≤ cellCount Ω S T := by positivity
  rw [h2] at h1
  change _ ≤ _ + _ * e
  nlinarith

end Halfspace
end PrivateForecast
end
