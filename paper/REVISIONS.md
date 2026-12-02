# Revisions from the Lean formalization

Every result in the paper was formalized in Lean; see `../README.md`. The paper contains no
errors. This file records what changed in the LaTeX source and what was deliberately left alone.

## Applied to the source

- **Introduction (`sections/introduction.tex`):** the paragraph on formal verification now says
  that every result and the exact values R₁, R₂, R₃ (Example 3.5) and the five-cycle R₁ are
  checked in Lean.
- **Section 3.1 (`sections/limit.tex`):** notes that the maximum defining β is attained, a fact
  used implicitly.
- **Remark 3.4(b) (`sections/limit.tex`):** "up to exponentially small terms" is now stated
  precisely. For every n, (λ{J∌i}(1 − K⁻ⁿ))ᵢ is achievable; conversely, for every n ≥ 1 and every
  achievable v, v + Ce^{−cn}·1 lies in the upward closure of the hull.
- **Corollary 6.1 (`sections/scale.tex`):**
  - "εₙ ↓ 0" is replaced by the admissibility condition εₙ ∈ (0, (1−α)^m / max{1,|H|}), which
    defining ν_εₙ needs anyway.
  - Monotonicity is never used.
  - εₙ → 0 follows from nεₙ² → 0 in the first case and is not needed in the second.
- **Proposition 6.3 (`sections/scale.tex`):** the hypothesis q_n → 0 is dropped, since it follows
  from nq_n → λ.
- **Proposition 6.4 (`sections/scale.tex`):** "for n ≥ 1" is added. With n = 0 the block game is
  trivial and has minimal regret 0.
- **Appendix B (`sections/appendix-computations.tex`):** a sentence notes that the values R₁–R₃,
  1/16, and the five-cycle R₁ and TV are also verified in Lean.
- **Appendix C (`sections/appendix-formal.tex`):** the paragraph "Results of this paper" is
  rewritten to cover all results. "Results with paper proofs only" is replaced by "Results
  certified outside Lean" (only R₄).
- **`main.tex`:** `\PaperLeanLocation` now points to the repository.

## Checked and left unchanged

An earlier draft of this list was based on a text extraction of the PDF, which had lost some
symbols. Against the source, these are already correct:

- **Theorem 7.1** is two-sided, with absolute value bars.
- **Remark 6.2** has C√κ′.

## Optional sharpenings (not applied; the paper's statements are true)

- **Proposition 5.1:** (2m+2)e^{−2nϵ⋆²} can be 4e^{−2nϵ⋆²}. Only the deviating player's two
  vectors rᵢ and tᵢ need accuracy at least α − ϵ⋆.
- **Proposition 5.2(ii):** 2m e^{−nκ²d²/2} can be 2e^{−nκ²d²/2}, for the same reason.
- **Remark 6.2:** an explicit constant is C = √(2K) with K = 2^m|H|²/(1−α)^m. The sharper form is
  lim sup Rₙ ≤ min{L, ½√(e^{Kκ′} − 1)}. This uses Rₙ ≤ TV(µ^⊗n, ν^⊗n) ≤ ½√((1+χ²)ⁿ − 1),
  which avoids Pinsker's inequality.
- **Proposition 6.3:** a non-asymptotic bound holds for every α ∈ [0,1], n ≥ 1 and M > 0:
  ½(1−(1−d)ⁿ) − 2n(1−α)/M − Md ≤ Rₙ ≤ ½(1−(1−d)ⁿ). The ceiling in M = ⌈√n⌉ is unnecessary.
- **Lemma 4.2(a):** positive state probability is needed only under µ.
- **Lemma 4.2(b), "if" direction (gluing):** holds for arbitrary finite structures with the same
  signal sets on J.
- **§3.1:** the garbling characterization of compatible singletons needs no common prior.
- **Theorem 3.2, lower bound:** the formal proof uses c = ξ²/2, a cruder Hoeffding range, rather
  than the paper's c = 2ξ². This is fine for "there are constants".
- **Theorem 7.1:** ρᵢ = 0 in the leading example needs only that ϕᵢ is one-to-one.

## Title, abstract length and order of Section 3

- **Title:** now *The Incentive Cost of Correlated Forecasts: Reproducing Bayes Correlated
  Equilibrium Outcomes across Independent Markets*. The old title, *Private Forecasts across
  Independent Markets*, named the setting but not the result.
- **Abstract:** cut to about 150 words, the limit at Econometrica and Theoretical Economics.
- **Keywords:** "common data sources" is added and "independent repetition" is dropped.
- **Section 3:** the leading example (§3.2) now comes before the limit theorem (§3.3), so the
  formula is met first in a concrete case.
