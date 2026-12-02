# Proposed revisions to the paper text

These changes follow from formalizing the whole paper in Lean, in this repository. They are
written as replacements for the current PDF text. Section and result numbers refer to the current
version.

None of the formalization uncovered an error in a theorem as stated, with one exception:
Theorem 7.1, whose statement is too weak for the conclusion drawn from it (item 7 below). The
other items are missing hypotheses, sharper constants, or wording that the formal statements pin
down.

---

## 1. Introduction (end of the paragraph before §1.1)

**Current:**
> The identity R = η is formally verified in Lean 4 (de Moura and Ullrich, 2021; The mathlib
> Community, 2020). A separate formalization covers the independent-market limit and several
> examples; Appendix C lists what is checked where.

**Proposed:**
> The identity R = η is formally verified in Lean 4 (de Moura and Ullrich, 2021; The mathlib
> Community, 2020). A separate formalization verifies every theorem, proposition, lemma and
> corollary of this paper, together with the exact values R₁ = 3/28, R₂ = 39/206 and the
> five-cycle value R₁ = 9/4720; Appendix C lists what is checked where.

(If R₃ = 501541/2126080 is also certified, add it to this list. See the note in Appendix C.)

## 2. Lemma 2.5

Add "for n ≥ 1" to the last sentence: "In particular, Rₙ is nondecreasing in n, and
Rₙ ≤ 1 − (1 − R₁)ⁿ for n ≥ 1."

## 3. Section 3.1 (after Definition 3.1)

Optional sharpening:
- "When every singleton is compatible, 1/β is the fractional covering number" holds as soon as
  every player belongs to some compatible group. For the downward-closed family C this is the
  same condition.
- The maximum defining β is attained, and β (hence L) is rational. Both facts are already used;
  both are now formally proved.
- The garbling characterization of compatible singletons needs no common-prior hypothesis. The
  garbling identity already forces equal state marginals.

## 4. Theorem 3.2

- "Rₙ < L for every n whenever L > 0" follows from the upper bound for every n ≥ 0, with no case
  distinction. When K = 1, L = 0 automatically.
- The proof of the lower bound gives c = 2ξ² because each Hoeffding term has range of length
  one. The formal proof uses the cruder range [−1, 1] and obtains c = ξ²/2. This is fine for
  "there are constants c, C > 0", so no change is needed. (Note only.)

## 5. Remark 3.4(b)

**Current:**
> Up to exponentially small terms in each coordinate, the achievable vectors are the
> coordinatewise upward closure of the convex hull of the vectors (1{i ∉ J})_{i∈I}, J ∈ C.

**Proposed** (precise version, formally verified):
> For every n ≥ 1, every lottery λ ∈ ∆(C) makes the vector (λ{J ∌ i}(1 − K⁻ⁿ))_{i∈I}
> achievable. Conversely, there are c, C > 0 such that for every achievable v the vector
> v + Ce^{−cn}·1 lies in the coordinatewise upward closure of the convex hull of the vectors
> (1{i ∉ J})_{i∈I}, J ∈ C.

## 6. Lemma 4.2 and Theorem 4.3

No change needed. Two optional precisions:
- In (a), positive probability of the states is needed only under µ. Under ν it follows from the
  coupling.
- The "if" direction of (b) (gluing) holds for arbitrary finite structures, provided the players
  in J have the same signal sets under µ and ν.

Proposition 4.5: the formal proof uses only Pr(t_u = t_v = θ | θ) > α² on an edge. The exact
value α² + εα(1 − α)/|E_G| stated in the text is correct.

## 7. Theorem 7.1 (substantive)

**Current:**
> there are constants c, C > 0 such that, for all n ≥ 1, R^fix_n − maxᵢ ρᵢ ≤ Ce^{−cn}.

**Proposed:**
> there are constants c, C > 0 such that, for all n ≥ 1, |R^fix_n − maxᵢ ρᵢ| ≤ Ce^{−cn}. In
> particular R^fix_n → maxᵢ ρᵢ.

**Reason:** the one-sided inequality does not imply the limit stated in the text after the
proof. The proof already establishes both directions: its "Lower bound" paragraph gives the
missing half. R^fix_n can lie strictly below maxᵢ ρᵢ for small n. For example, take an
uninformative source and a target signal of accuracy 0.51. Then ρ = 1/2, but R^fix₁ ≈ 0.01. So
the lower bound is not vacuous.

Also, in the last paragraph of §7: ρᵢ = 0 in the leading example needs only that ϕᵢ is
one-to-one. The clause "and ψᵢ" can be dropped.

## 8. Proposition 5.1

Optional sharpening of the constant. Only the deviating player's two vectors r_i and t_i need
accuracy at least α − ϵ⋆, not all 2m vectors. The bound therefore improves to

  L − 2|H|e^{−n∆²/8} − 4e^{−2nϵ⋆²}.

In the proof: "With probability at least 1 − 2b_n, both r_i and t_i have accuracy at least
α − ϵ⋆." The paper's version remains true. Strict optimality needs n ≥ 1 and d > 0 (so that
0 < b_n < 1), which hold under the standing assumption H ≠ ∅.

## 9. Proposition 5.2(ii)

Optional: the factor 2m in 2m e^{−nκ²d²/2} can be replaced by 2, for the same reason. The
explicit bound holds once ζₙ ≤ κd/2.

## 10. Corollary 6.1

- The hypothesis "εₙ ↓ 0" can be replaced by "0 < εₙ < (1 − α)^m / max{1, |H|} for all n". In
  the first half, εₙ → 0 is implied by nεₙ² → 0. In the second half, only admissibility is used.
- First half, alternative argument (used in the formalization; it avoids Pinsker and relative
  entropy): Rₙ ≤ TV(µ^⊗n, ν_εₙ^⊗n) ≤ ½ √((1 + χ²(ν_εₙ‖µ))ⁿ − 1), and χ²(ν_ε‖µ) ≤ Kε² with
  K = 2^m|H|²/(1 − α)^m.
- The formalization confirms the identity ∆ = 2^{m−1}εₙ (TV as half the L¹ distance).

## 11. Remark 6.2

**Current:** lim supₙ Rₙ ≤ min{L, Cκ′}.

**Proposed:** lim supₙ Rₙ ≤ min{L, ½√(e^{Kκ′} − 1)} ≤ min{L, C√κ′}, with
K = 2^m|H|²/(1 − α)^m and C = √(2K), constants that depend only on D and α.

(If the PDF's "Cκ′" is an extraction artifact of "C√κ′", only the explicit constants are new.)

## 12. Proposition 6.3

- The hypothesis qₙ → 0 is implied by nqₙ → λ and can be dropped.
- Optional non-asymptotic statement, formally verified, for every α ∈ [0, 1], n ≥ 1 and M > 0:
  ½(1 − (1 − d)ⁿ) − 2n(1 − α)/M − Md ≤ Rₙ ≤ ½(1 − (1 − d)ⁿ), with d = 2α(1 − α).
- In the proof, M = √n works directly; the ceiling is unnecessary.

## 13. Propositions 6.4 and 6.5

- Prop 6.4: add "n ≥ 1". For n = 0 the block game is trivial and has minimal regret 0.
- Prop 6.5: "let (γ, g) attain η(µ, ν)" can be replaced by "let (γ, g) be any coupling and
  kernels". The argument gives regret at most 2C·eᵢ(γ, gᵢ) for each such choice, and taking the
  infimum gives 2CR₁.
- In the proof of 6.5, the deviation in the replacement world is a randomized deviation that
  depends on (sᵢ, aᵢ). Obedience is used against such deviations, as justified in §2.2.

## 14. Appendix C (replace "Results of this paper" and "Results with paper proofs only")

> **Results of this paper.** All results of this paper are checked in a separate Lean package
> that builds on the public development (https://github.com/Arthur742Ramos/private-forecast).
> This covers every numbered theorem, proposition, lemma and corollary, and Remarks 2.4 and
> 3.4(b) in the precise form given in the text:
> - Lemma 2.5 for blocks.
> - Rationality and attainment of β, and its identification with the fractional covering number.
> - Theorem 3.2 with both exponential bounds, and Corollary 3.3.
> - Example 3.5: R₁ = 3/28, the reverse cost 1/16, and limₙ Rₙ = 1/2.
> - Lemma 4.2, Theorem 4.3 (including C(µ, ν_ε) = D), Corollary 4.4, Proposition 4.5, and
>   Example 4.6: L = 3/5 and TV(µ, ν) = 189/16384.
> - Propositions 5.1 and 5.2, Corollary 6.1, Remark 6.2, Propositions 6.3–6.5, and Theorem 7.1.
>
> The operational statements of Sections 5 and 6.3 use the game, obedience, reproduction and
> regret definitions of the public development described above. The exact values R₂ = 39/206
> and, for the five-cycle, R₁ = 9/4720 are certified inside Lean by exact primal and dual
> solutions of the linear program of Appendix B, checked by kernel computation in rational
> arithmetic. An audit of the axioms confirms that all proofs depend only on propext,
> Classical.choice and Quot.sound.
>
> **Results certified outside Lean.** The values R₃ and R₄ of Table 2 are certified by the
> exact computations of Appendix B but are not checked in Lean; the linear programs are too
> large for proof checking by kernel computation.

(Adjust the last paragraph if R₃ is certified in Lean.)
