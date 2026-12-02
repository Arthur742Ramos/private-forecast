module

public import PrivateForecast.Covering

/-!
# Upper bound of the independent-market limit (Theorem 3.2, upper half)

For a lottery `λ` over compatible groups, draw a group `J ∼ λ` once for the whole block,
couple the `n` markets independently with a coupling that witnesses compatibility of `J`, and
let every player of `J` use the product of its witnessing kernels; players outside `J`
output a uniformly distributed vector. Each player's simulation error is then at most
`λ{J ∌ i} (1 - |T_i|^{-n})`, which gives `R_n ≤ L (1 - K^{-n})`.
-/

@[expose] public section


open scoped BigOperators
open Finset

noncomputable section
namespace PrivateForecast
open QIS

/-! ### Mixtures and products of finite laws -/

section Laws
variable {X : Type*} [Fintype X]

/-- A finite mixture of laws. -/
def mixLaw {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (p : ι → Law X) : Law X where
  weight x := ∑ j, w j * p j x
  nonneg x := sum_nonneg fun j _ ↦ mul_nonneg (hw j) ((p j).nonneg x)
  sum_one := by
    unfold mass
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have h : ∀ j, ∑ x, p j x = 1 := fun j ↦ (p j).sum_one
    simp [h, hs]

/-- The product of `n` laws on a common finite type. -/
def prodLaw {n : ℕ} (p : Fin n → Law X) : Law (Fin n → X) where
  weight z := ∏ k, p k (z k)
  nonneg z := prod_nonneg fun k _ ↦ (p k).nonneg _
  sum_one := by
    have h : ∀ k, ∑ x, p k x = 1 := fun k ↦ (p k).sum_one
    unfold mass
    calc ∑ z : Fin n → X, ∏ k, p k (z k) = ∏ k, ∑ x, p k x :=
          (Fintype.prod_sum (fun k x ↦ p k x)).symm
      _ = 1 := by simp [h]

theorem tv_mix_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (a b : ι → X → ℝ) :
    tv (fun x ↦ ∑ j, w j * a j x) (fun x ↦ ∑ j, w j * b j x) ≤ ∑ j, w j * tv (a j) (b j) := by
  unfold tv
  have h : ∀ x, |∑ j, w j * a j x - ∑ j, w j * b j x| ≤ ∑ j, w j * |a j x - b j x| := by
    intro x
    rw [← Finset.sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ ↦ ?_))
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw j)]
  calc (∑ x, |∑ j, w j * a j x - ∑ j, w j * b j x|) / 2
      ≤ (∑ x, ∑ j, w j * |a j x - b j x|) / 2 :=
        div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ h x) (by norm_num)
    _ = ∑ j, w j * ((∑ x, |a j x - b j x|) / 2) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
        ring

end Laws

/-! ### Row distances -/

section Rows
variable {S T X : Type*} [Fintype S] [Fintype T] [Fintype X]

theorem distance_nonneg (m : S → T → X → ℝ) (g : S → Law T) : 0 ≤ Rows.distance m g :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ tv_nonneg _ _

/-- Mixing row families with a common old law and mixing the kernels with the same weights
does not increase the distance beyond the average distance. -/
theorem distance_mix_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1) (m : ι → S → T → X → ℝ) (g : ι → S → Law T) (o : S → X → ℝ)
    (ho : ∀ j, Rows.old (m j) = o) :
    Rows.distance (fun s t x ↦ ∑ j, w j * m j s t x) (fun s ↦ mixLaw w hw hs (fun j ↦ g j s)) ≤
      ∑ j, w j * Rows.distance (m j) (g j) := by
  have hold : Rows.old (fun s t x ↦ ∑ j, w j * m j s t x) = o := by
    funext s x
    unfold Rows.old
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have h : ∀ j, ∑ t, m j s t x = o s x := fun j ↦ congrFun (congrFun (ho j) s) x
    simp [h, ← Finset.sum_mul, hs]
  unfold Rows.distance
  rw [hold]
  calc ∑ s, ∑ t, tv (fun x ↦ ∑ j, w j * m j s t x)
        (fun x ↦ (mixLaw w hw hs fun j ↦ g j s) t * o s x)
      ≤ ∑ s, ∑ t, ∑ j, w j * tv (m j s t) (fun x ↦ g j s t * o s x) := by
        refine sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦ ?_
        refine le_of_eq_of_le ?_ (tv_mix_le w hw (fun j ↦ m j s t) (fun j x ↦ g j s t * o s x))
        congr 1
        funext x
        simp [mixLaw, Finset.sum_mul, mul_assoc]
    _ = ∑ j, w j * ∑ s, ∑ t, tv (m j s t) (fun x ↦ g j s t * Rows.old (m j) s x) := by
        simp_rw [ho, Finset.mul_sum]
        symm
        rw [Finset.sum_comm]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]

/-- A pointwise lemma: a nonnegative vector of total mass `W` is at L¹ distance at most
`2 W (1 - 1/N)` from the uniform vector of the same mass. -/
theorem sum_abs_sub_uniform_le [Nonempty T] (a : T → ℝ) (ha : ∀ t, 0 ≤ a t) :
    ∑ t, |a t - (1 / Fintype.card T) * ∑ t', a t'| ≤
      2 * (1 - 1 / Fintype.card T) * ∑ t', a t' := by
  have hN : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  generalize hcdef : (1 / (Fintype.card T : ℝ)) * ∑ t', a t' = c
  have hc : (Fintype.card T : ℝ) * c = ∑ t', a t' := by
    rw [← hcdef]; field_simp
  have hc0 : 0 ≤ c := by rw [← hcdef]; exact mul_nonneg (by positivity) (sum_nonneg fun t _ ↦ ha t)
  have key : ∀ t, |a t - c| = a t + c - 2 * min (a t) c := by
    intro t
    rcases le_total (a t) c with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
  obtain ⟨t₀, -, ht₀⟩ : ∃ t ∈ (univ : Finset T), c ≤ a t := by
    apply Finset.exists_le_of_sum_le univ_nonempty
    simp only [sum_const, card_univ, nsmul_eq_mul, hc]
    exact le_rfl
  have hmin : c ≤ ∑ t, min (a t) c := by
    have h1 := Finset.single_le_sum (f := fun t ↦ min (a t) c)
      (fun t _ ↦ le_min (ha t) hc0) (mem_univ t₀)
    simpa [min_eq_right ht₀] using h1
  simp_rw [key]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [hc]
  have e : 2 * (1 - 1 / (Fintype.card T : ℝ)) * ∑ t', a t' = 2 * ∑ t', a t' - 2 * c := by
    rw [← hcdef]; ring
  rw [e]
  linarith

/-- Replacing the new signal by an independent uniform draw costs at most `1 - 1/N` of the
total old mass. -/
theorem distance_uniform_le [Nonempty T] (m : S → T → X → ℝ) (hm : ∀ s t x, 0 ≤ m s t x) :
    Rows.distance m (fun _ ↦ uniform) ≤
      (1 - 1 / Fintype.card T) * ∑ s, ∑ x, Rows.old m s x := by
  calc Rows.distance m (fun _ ↦ uniform)
      = ∑ s, ∑ x, (∑ t, |m s t x - 1 / Fintype.card T * Rows.old m s x|) / 2 := by
        unfold Rows.distance tv
        refine sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
        rfl
    _ ≤ ∑ s, ∑ x, (1 - 1 / Fintype.card T) * Rows.old m s x := by
        refine sum_le_sum fun s _ ↦ sum_le_sum fun x _ ↦ ?_
        have := sum_abs_sub_uniform_le (fun t ↦ m s t x) (fun t ↦ hm s t x)
        unfold Rows.old
        linarith
    _ = _ := by simp [Finset.mul_sum]

end Rows

/-! ### Couplings -/

section Couplings
variable {Ω S T : Type} [Fintype Ω] [Fintype S] [Fintype T]
  {P : Information Ω S} {Q : Information Ω T}

/-- A finite mixture of couplings of the same two structures. -/
def mixCoupling {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1) (C : ι → Coupling P Q) : Coupling P Q where
  weight ω s t := ∑ j, w j * (C j).weight ω s t
  nonneg ω s t := sum_nonneg fun j _ ↦ mul_nonneg (hw j) ((C j).nonneg ω s t)
  left ω s := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (C _).left]
    rw [← Finset.sum_mul, hs, one_mul]
  right ω t := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (C _).right]
    rw [← Finset.sum_mul, hs, one_mul]

theorem mixCoupling_rows {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1) (C : ι → Coupling P Q) {O N : Type*} (o : S → O) (n : T → N) :
    (mixCoupling w hw hs C).rows o n = fun r z x ↦ ∑ j, w j * (C j).rows o n r z x := by
  classical
  funext r z x
  unfold Coupling.rows
  by_cases h : o x.2 = r
  · simp only [h, ite_true, mixCoupling]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    split <;> simp
  · simp [h]

/-- Total old mass of the rows of any coupling is one. -/
theorem sum_old_rows (C : Coupling P Q) {O N : Type*} [Fintype O] [Fintype N] (o : S → O) (n : T → N) :
    ∑ r, ∑ x, Rows.old (C.rows o n) r x = 1 := by
  classical
  simp_rw [C.old_rows]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  exact P.total

/-- A zero distance forces every row to equal the simulated row. -/
theorem rows_eq_of_distance_zero {O N X : Type*} [Fintype O] [Fintype N] [Fintype X]
    (m : O → N → X → ℝ) (g : O → Law N) (h : Rows.distance m g = 0) (r : O) (z : N) (x : X) :
    m r z x = g r z * Rows.old m r x := by
  unfold Rows.distance at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ sum_nonneg fun z _ ↦ tv_nonneg _ _)).mp
    h r (mem_univ r)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ tv_nonneg _ _)).mp h1 z (mem_univ z)
  unfold tv at h2
  have h3 : ∑ x, |m r z x - g r z * Rows.old m r x| = 0 := by linarith
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ abs_nonneg _)).mp h3 x (mem_univ x)
  linarith [abs_eq_zero.mp h4]

end Couplings

/-! ### Independent markets -/

section Power
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
  {S T : I → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]

theorem sum_prod_market {U : I → Type} [∀ i, Fintype (U i)] {n : ℕ}
    (F : Fin n → Profile U → ℝ) :
    ∑ t : Profile (fun i ↦ Fin n → U i), ∏ k, F k (market t k) = ∏ k, ∑ t, F k t := by
  rw [Fintype.sum_equiv (marketEquiv U n) (fun t ↦ ∏ k, F k (market t k))
    (fun t ↦ ∏ k, F k (t k)) (fun _ ↦ rfl)]
  exact (Fintype.prod_sum F).symm

theorem power_prior (P : Information Ω (Profile S)) (n : ℕ) (θ : Fin n → Ω) :
    (power P n).prior θ = ∏ k, P.prior (θ k) := by
  unfold Information.prior mass
  exact sum_prod_market (fun k s ↦ P.weight (θ k) s)

theorem power_prior_eq {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (h : P.prior = Q.prior) (n : ℕ) : (power P n).prior = (power Q n).prior := by
  funext θ
  rw [power_prior, power_prior, h]

/-- Independent repetition of one coupling across the `n` markets. -/
def powerCoupling {P : Information Ω (Profile S)} {Q : Information Ω (Profile T)}
    (C : Coupling P Q) (n : ℕ) : Coupling (power P n) (power Q n) where
  weight θ s t := ∏ k, C.weight (θ k) (market s k) (market t k)
  nonneg θ s t := prod_nonneg fun k _ ↦ C.nonneg _ _ _
  left θ s := by
    rw [sum_prod_market (fun k t ↦ C.weight (θ k) (market s k) t)]
    simp only [C.left]
    rfl
  right θ t := by
    rw [sum_prod_market (fun k s ↦ C.weight (θ k) s (market t k))]
    simp only [C.right]
    rfl

/-- Product of one player's private kernels, market by market. -/
def powerKernel {i : I} {n : ℕ} (g : S i → Law (T i)) (r : Fin n → S i) : Law (Fin n → T i) :=
  prodLaw (fun k ↦ g (r k))

/-- If a coupling gives player `i` simulation error zero in one market, the repeated
coupling gives it simulation error zero with the product kernel. -/
theorem powerCoupling_simError_zero {P : Information Ω (Profile S)}
    {Q : Information Ω (Profile T)} (C : Coupling P Q) (i : I) (g : S i → Law (T i))
    (h : simError C i g = 0) (n : ℕ) :
    simError (powerCoupling C n) i (powerKernel g) = 0 := by
  classical
  have hrow := rows_eq_of_distance_zero _ _ h
  unfold simError Rows.distance
  refine sum_eq_zero fun r _ ↦ sum_eq_zero fun z _ ↦ ?_
  have : (powerCoupling C n).rows (fun s ↦ s i) (fun t ↦ t i) r z =
      fun x ↦ powerKernel g r z * Rows.old ((powerCoupling C n).rows (fun s ↦ s i)
        (fun t ↦ t i)) r x := by
    funext x
    rw [Coupling.old_rows]
    by_cases hx : x.2 i = r
    · simp only [Coupling.rows, hx, ite_true]
      have hind : ∀ t : Profile (fun i ↦ Fin n → T i),
          (if t i = z then (powerCoupling C n).weight x.1 x.2 t else 0) =
            ∏ k, (if market t k i = z k then C.weight (x.1 k) (market x.2 k) (market t k)
              else 0) := by
        intro t
        by_cases ht : t i = z
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
          have hm : ∀ k, (market t k i = z k) = True := fun k ↦ by simp [market, ht]
          simp only [hm, ite_true]
          rfl
        · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
          obtain ⟨k, hk⟩ : ∃ k, t i k ≠ z k := by
            by_contra hc; push Not at hc; exact ht (funext hc)
          exact (Finset.prod_eq_zero (mem_univ k) (ite_eq_right_iff.mpr (fun h ↦ absurd h hk))).symm
      trans ∑ t : Profile (fun i ↦ Fin n → T i), ∏ k,
        (if market t k i = z k then C.weight (x.1 k) (market x.2 k) (market t k) else 0)
      · convert (sum_congr rfl fun t _ ↦ hind t :
          (∑ t : Profile (fun i ↦ Fin n → T i), if t i = z then
            (powerCoupling C n).weight x.1 x.2 t else 0) = _)
      rw [sum_prod_market (fun k t ↦ if t i = z k then
        C.weight (x.1 k) (market x.2 k) t else 0)]
      have hk : ∀ k, (∑ t : Profile T, if t i = z k then C.weight (x.1 k) (market x.2 k) t
          else 0) = g (r k) (z k) * P.weight (x.1 k) (market x.2 k) := by
        intro k
        have := hrow (r k) (z k) (x.1 k, market x.2 k)
        rw [Coupling.old_rows] at this
        have hrk : market x.2 k i = r k := by simp [market, ← hx]
        simpa [Coupling.rows, hrk] using this
      simp_rw [hk]
      rw [Finset.prod_mul_distrib]
      rfl
    · simp [Coupling.rows, hx]
  rw [this]
  simp [tv]

/-- Mixture over a lottery of groups of repeated witnessing couplings. -/
theorem simError_lottery_le [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    (W : Finset I → Coupling P Q × ((i : I) → S i → Law (T i)))
    (hW : ∀ J, Compatible P Q J → ∀ i ∈ J, simError (W J).1 i ((W J).2 i) = 0)
    (lot : Lottery (Compatible P Q)) (n : ℕ) (i : I) :
    simError (mixCoupling lot.weight lot.nonneg lot.total (fun J ↦ powerCoupling (W J).1 n)) i
      (fun r ↦ mixLaw lot.weight lot.nonneg lot.total
        (fun J ↦ if i ∈ J then powerKernel ((W J).2 i) r else uniform)) ≤
      (1 - lot.cover i) * (1 - 1 / (Fintype.card (T i) : ℝ) ^ n) := by
  classical
  unfold simError
  rw [mixCoupling_rows]
  set m : Finset I → (Fin n → S i) → (Fin n → T i) → (Fin n → Ω) × Profile (fun i ↦ Fin n → S i)
      → ℝ := fun J ↦ (powerCoupling (W J).1 n).rows (fun s ↦ s i) (fun t ↦ t i)
  have ho : ∀ J, Rows.old (m J) = Rows.old (m ∅) := by
    intro J
    funext r x
    simp only [m, Coupling.old_rows]
  refine (distance_mix_le lot.weight lot.nonneg lot.total m
    (fun J r ↦ if i ∈ J then powerKernel ((W J).2 i) r else uniform) _ ho).trans ?_
  have hu : (1 : ℝ) / (Fintype.card (Fin n → T i) : ℝ) = 1 / (Fintype.card (T i) : ℝ) ^ n := by
    simp
  have hterm : ∀ J, lot.weight J * Rows.distance (m J)
      (fun r ↦ if i ∈ J then powerKernel ((W J).2 i) r else uniform) ≤
      lot.weight J * (if i ∈ J then 0 else (1 - 1 / (Fintype.card (T i) : ℝ) ^ n)) := by
    intro J
    by_cases hc : Compatible P Q J
    · apply mul_le_mul_of_nonneg_left _ (lot.nonneg J)
      by_cases hi : i ∈ J
      · simp only [hi, ite_true]
        exact (powerCoupling_simError_zero _ i _ (hW J hc i hi) n).le
      · simp only [hi, ite_false]
        have := distance_uniform_le (m J) (fun r z x ↦ Coupling.rows_nonneg _ _ _ _ _ _)
        rw [sum_old_rows, mul_one, hu] at this
        exact this
    · simp [lot.support J hc]
  refine (sum_le_sum fun J _ ↦ hterm J).trans (le_of_eq ?_)
  unfold Lottery.cover
  have : ∑ J, lot.weight J * (if i ∈ J then 0 else (1 - 1 / (Fintype.card (T i) : ℝ) ^ n)) =
      (∑ J, lot.weight J - ∑ J, if i ∈ J then lot.weight J else 0) *
        (1 - 1 / (Fintype.card (T i) : ℝ) ^ n) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine sum_congr rfl fun J _ ↦ ?_
    split <;> ring
  rw [this, lot.total]

/-- **Upper bound for a fixed lottery.** For every lottery `λ` over compatible groups and every
`n`, some coupling of `μ^{⊗n}` and `ν^{⊗n}` with private kernels gives player `i` an error at
most `λ{J ∌ i} (1 - |T_i|^{-n})`. -/
theorem exists_power_witness [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior)
    (lot : Lottery (Compatible P Q)) (n : ℕ) :
    ∃ C : Coupling (power P n) (power Q n), ∃ G : (i : I) → (Fin n → S i) → Law (Fin n → T i),
      ∀ i, simError C i (G i) ≤ (1 - lot.cover i) * (1 - 1 / (Fintype.card (T i) : ℝ) ^ n) := by
  classical
  have hw : ∀ J : Finset I, ∃ CG : Coupling P Q × ((i : I) → S i → Law (T i)),
      Compatible P Q J → ∀ i ∈ J, simError CG.1 i (CG.2 i) = 0 := by
    intro J
    by_cases h : Compatible P Q J
    · obtain ⟨C, g, hg⟩ := h
      exact ⟨(C, g), fun _ ↦ hg⟩
    · exact ⟨(independentCoupling P Q hprior uniform, fun i _ ↦ uniform),
        fun h' ↦ absurd h' h⟩
  choose W hW using hw
  exact ⟨_, _, simError_lottery_le P Q W hW lot n⟩

theorem compatible_empty (P : Information Ω (Profile S)) (Q : Information Ω (Profile T))
    [∀ i, Nonempty (T i)] (hprior : P.prior = Q.prior) : Compatible P Q ∅ :=
  ⟨independentCoupling P Q hprior uniform, fun _ _ ↦ uniform, by simp⟩

/-- The largest target alphabet `K = max_i |T_i|`. -/
def maxCard (T : I → Type) [∀ i, Fintype (T i)] : ℕ := univ.sup fun i ↦ Fintype.card (T i)

/-- **Theorem 3.2, upper bound, statistical form.** `η_n ≤ L (1 - K^{-n})`. -/
theorem eta_power_le [Nonempty I] [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior)
    (n : ℕ) :
    eta (power P n) (power Q n) ≤ limitValue P Q * (1 - 1 / (maxCard T : ℝ) ^ n) := by
  classical
  have hK : ∀ i, (Fintype.card (T i) : ℝ) ≤ maxCard T := fun i ↦ by
    exact_mod_cast Finset.le_sup (f := fun i ↦ Fintype.card (T i)) (mem_univ i)
  have hu : ∀ i, 1 - 1 / (Fintype.card (T i) : ℝ) ^ n ≤ 1 - 1 / (maxCard T : ℝ) ^ n := by
    intro i
    have h0 : (0 : ℝ) < Fintype.card (T i) := by exact_mod_cast Fintype.card_pos
    have : 1 / (maxCard T : ℝ) ^ n ≤ 1 / (Fintype.card (T i) : ℝ) ^ n :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le (hK i) n)
    linarith
  have hu0 : ∀ i, 0 ≤ 1 - 1 / (Fintype.card (T i) : ℝ) ^ n := by
    intro i
    have h1 : (1 : ℝ) ≤ Fintype.card (T i) := by exact_mod_cast Fintype.card_pos
    have : 1 / (Fintype.card (T i) : ℝ) ^ n ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ h1) (by positivity)
    linarith
  have hL0 : 0 ≤ limitValue P Q := by unfold limitValue; linarith [coverValue_le_one (𝒞 := Compatible P Q)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hM : 0 ≤ 1 - 1 / (maxCard T : ℝ) ^ n := (hu0 (Classical.arbitrary I)).trans (hu _)
  have hM1 : 1 - 1 / (maxCard T : ℝ) ^ n ≤ 1 := by
    have : 0 ≤ 1 / (maxCard T : ℝ) ^ n := by positivity
    linarith
  obtain ⟨lot, hlot⟩ := exists_lottery_near (compatible_empty P Q hprior) hε
  obtain ⟨C, G, hCG⟩ := exists_power_witness P Q hprior lot n
  have hv : 0 ≤ (limitValue P Q + ε) * (1 - 1 / (maxCard T : ℝ) ^ n) :=
    mul_nonneg (by linarith) hM
  have := QIS.IndependentProduct.eta_le_feasible (fun i (s : Profile (fun i ↦ Fin n → S i)) ↦ s i)
    (fun i (t : Profile (fun i ↦ Fin n → T i)) ↦ t i) hv C G (fun i ↦ (hCG i).trans ?_)
  · calc eta (power P n) (power Q n) ≤ (limitValue P Q + ε) * (1 - 1 / (maxCard T : ℝ) ^ n) :=
          this
      _ ≤ limitValue P Q * (1 - 1 / (maxCard T : ℝ) ^ n) + ε := by nlinarith
  · have hc : 1 - lot.cover i ≤ limitValue P Q + ε := by
      unfold limitValue; linarith [hlot i]
    exact mul_le_mul hc (hu i) (hu0 i) (by linarith)

/-- **Theorem 3.2, upper bound.** `R_n ≤ L (1 - K^{-n})` for every `n`. -/
theorem marketCost_le [Nonempty I] [∀ i, Nonempty (S i)] [∀ i, Nonempty (T i)]
    (P : Information Ω (Profile S)) (Q : Information Ω (Profile T)) (hprior : P.prior = Q.prior)
    (n : ℕ) :
    marketCost P Q n ≤ limitValue P Q * (1 - 1 / (maxCard T : ℝ) ^ n) := by
  unfold marketCost cost
  rw [operational_eq_statistical _ _ (power_prior_eq hprior n)]
  exact eta_power_le P Q hprior n

end Power
end PrivateForecast
end
