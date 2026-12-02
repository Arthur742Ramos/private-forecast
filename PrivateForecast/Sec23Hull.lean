module

public import PrivateForecast.Sec23Cover
public import PrivateForecast.Sec23Vectors

/-!
# Remark 3.4(b), membership form

* `exists_lottery_of_halfspace` (finite minimax, via Sion's theorem in Mathlib): if a vector `u`
  satisfies every half-space inequality `min_{J ∈ 𝒞} ∑_i w_i 1{i ∉ J} ≤ ∑_i w_i u_i`,
  `w ∈ Δ(I)`, then `u` lies in the upward closure of the convex hull of
  `{(1{i ∉ J})_i : J ∈ 𝒞}`: some lottery `λ` on `𝒞` has `λ{J ∌ i} ≤ u_i` for every `i`.
* `achievable_mem_hull`: there are `c, C > 0` such that for every `n ≥ 1` and every achievable
  `v`, the vector `v + C e^{-cn} · 1` lies in that upward closure.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

section Minimax
variable {I : Type} [Fintype I] [DecidableEq I] {𝒞 : Finset I → Prop}

theorem convex_lotterySet : Convex ℝ (lotterySet 𝒞) := by
  rintro x ⟨hx0, hx1, hxs⟩ y ⟨hy0, hy1, hys⟩ a b ha hb hab
  refine ⟨fun J ↦ ?_, ?_, fun J hJ ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx0 J)) (mul_nonneg hb (hy0 J))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx1, hy1, mul_one, hab]
  · simp [hxs J hJ, hys J hJ]

/-- **Finite minimax step.** Half-space inequalities for all player weights give a lottery
dominated by `u` coordinatewise. -/
theorem exists_lottery_of_halfspace [Nonempty I] (u : I → ℝ)
    (h : ∀ w ∈ Duality.weightSimplex I, ∃ J, 𝒞 J ∧
      (∑ i, w i * if i ∉ J then 1 else 0) ≤ ∑ i, w i * u i) :
    ∃ lot : Lottery 𝒞, ∀ i, (∑ J, if i ∉ J then lot.weight J else 0) ≤ u i := by
  classical
  -- the bilinear payoff `f(λ, w) = ∑_i w_i (λ{J ∌ i} - u_i)`
  let c : I → Finset I → ℝ := fun i J ↦ if i ∉ J then 1 else 0
  let f : (Finset I → ℝ) → (I → ℝ) → ℝ :=
    fun x w ↦ ∑ i, w i * ((∑ J, c i J * x J) - u i)
  have hwne : (Duality.weightSimplex I).Nonempty := by
    let i₀ := Classical.arbitrary I
    refine ⟨fun j ↦ if i₀ = j then 1 else 0, fun j ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩
  obtain ⟨w₀, hw₀⟩ := hwne
  obtain ⟨J₀, hJ₀, -⟩ := h w₀ hw₀
  have hXne : (lotterySet 𝒞).Nonempty := ⟨_, lottery_mem (Lottery.pure J₀ hJ₀)⟩
  have hconvx : ∀ w, ConvexOn ℝ (lotterySet 𝒞) (fun x ↦ f x w) := by
    intro w
    refine ⟨convex_lotterySet, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
    simp only [f, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have e1 : ∑ J, c i J * (a * x J) = a * ∑ J, c i J * x J := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ ↦ by ring
    have e2 : ∑ J, c i J * (b * y J) = b * ∑ J, c i J * y J := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ ↦ by ring
    rw [e1, e2]
    linear_combination (w i * u i) * hab
  have hconcw : ∀ x, ConcaveOn ℝ (Duality.weightSimplex I) (f x) := by
    intro x
    refine ⟨Duality.convex_weightSimplex, fun w _ w' _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [f, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
      Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨a, ha, b, hb, hs⟩ := Sion.exists_isSaddlePointOn (f := f)
    hXne convex_lotterySet isCompact_lotterySet
    (fun w _ ↦ (by fun_prop : Continuous (fun x ↦ f x w)).continuousOn.lowerSemicontinuousOn)
    (fun w _ ↦ (hconvx w).quasiconvexOn) Duality.convex_weightSimplex ⟨w₀, hw₀⟩
    Duality.isCompact_weightSimplex
    (fun x _ ↦ (by fun_prop : Continuous (f x)).continuousOn.upperSemicontinuousOn)
    (fun x _ ↦ (hconcw x).quasiconcaveOn)
  -- the best response to `b` is a pure group with payoff `≤ 0`
  obtain ⟨J, hJ, hJb⟩ := h b hb
  have hpure : f (Lottery.pure J hJ).weight b ≤ 0 := by
    have : ∀ i, (∑ J', c i J' * (Lottery.pure J hJ).weight J') = c i J := by
      intro i
      rw [Fintype.sum_eq_single J]
      · simp [Lottery.pure]
      · intro J' hJ'; simp [Lottery.pure, hJ']
    simp only [f, this, mul_sub, Finset.sum_sub_distrib, c]
    linarith
  refine ⟨lotteryOf ha, fun i ↦ ?_⟩
  have hei : (fun j ↦ if i = j then (1 : ℝ) else 0) ∈ Duality.weightSimplex I :=
    ⟨fun j ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩
  have := (hs _ (lottery_mem (Lottery.pure J hJ)) _ hei).trans hpure
  simp only [f, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true] at this
  have hc : (∑ J, c i J * a J) = ∑ J, if i ∉ J then (lotteryOf ha).weight J else 0 :=
    Finset.sum_congr rfl fun J _ ↦ by simp only [c, lotteryOf]; split_ifs <;> simp
  linarith

end Minimax

section Membership
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (S i)]
  [∀ i, DecidableEq (T i)]

/-- **Remark 3.4(b), outer approximation, membership form.** There are `c, C > 0` such that for
every `n ≥ 1` and every vector `v` achievable with `n` markets, `v + C e^{-cn} · 1` lies in the
upward closure of the convex hull of `{(1{i ∉ J})_i : J ∈ 𝒞}`: some lottery `λ` on the compatible
groups has `λ{J ∌ i} ≤ v_i + C e^{-cn}` for every player `i`. -/
theorem achievable_mem_hull [Nonempty I] [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior) :
    ∃ c > 0, ∃ K > 0, ∀ n : ℕ, 0 < n → ∀ v : I → ℝ, Achievable P Q n v →
      ∃ lot : Lottery (Compatible P Q), ∀ i,
        (∑ J, if i ∉ J then lot.weight J else 0) ≤ v i + K * Real.exp (-c * n) := by
  obtain ⟨c, hc, K, hK, h⟩ := achievable_halfspace P Q hprior
  refine ⟨c, hc, K, hK, fun n hn v hv ↦ exists_lottery_of_halfspace _ fun w hw ↦ ?_⟩
  obtain ⟨J, hJ, hJw⟩ := h n hn v hv w hw.1 hw.2
  refine ⟨J, hJ, hJw.trans (le_of_eq ?_)⟩
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw.2, one_mul]

end Membership
end PrivateForecast
end
