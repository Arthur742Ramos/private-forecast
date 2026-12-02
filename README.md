# Private forecasts across independent markets — Lean formalization

This is a Lean 4 / Mathlib formalization of the results listed in Appendix C of *Private
Forecasts across Independent Markets: Replication and the Incentive Cost of Preserving Bayes
Correlated Equilibrium Outcomes*. It builds on the companion library
[quantitative-individual-sufficiency-lean](https://github.com/Arthur742Ramos/quantitative-individual-sufficiency-lean)
at commit `cd4a67a`. That library supplies the operational cost `R`, the statistical cost `η`
and the identity `R = η` (Theorem 2.3).

```bash
lake build
```

The toolchain is `leanprover/lean4:v4.35.0`. The package contains no `sorry`. The main theorems
depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Paper results and Lean declarations

| Paper | Lean | File |
|---|---|---|
| Definitions: `R_n`, `𝒞(μ,ν)`, lotteries, `β(𝒞)`, `L = 1 - β` | `marketCost`, `Compatible`, `Lottery`, `coverValue`, `limitValue` | `Defs.lean` |
| Thm 3.2, upper bound `R_n ≤ L(1 - K^{-n})` | `marketCost_le` (statistical form: `eta_power_le`) | `UpperBound.lean` |
| Thm 3.2, lower bound `R_n ≥ L - C e^{-cn}` | `marketCost_ge`, `eta_power_ge` | `Limit.lean` |
| Thm 3.2, both bounds together | `independent_market_bounds` | `Limit.lean` |
| Thm 3.2, `R_n → L` | `tendsto_marketCost` | `Limit.lean` |
| Separation threshold ξ (compactness) | `exists_threshold` | `Separation.lean` |
| Hoeffding tails used in the proof | `hoeffding_finite_abs'`, `concentration`, `marginal_tail`, `simulated_tail` | `Hoeffding.lean`, `Transfer.lean`, `Tails.lean` |
| Random compatible group and its error bound | `exists_large_error` | `LowerBound.lean` |
| Cor 3.3 (two players: 0, 1/2, 1) | `two_player_trichotomy`, `two_player_limit_zero/half/one` | `Corollaries.lean` |
| Cor 4.4: `β(𝒟_k) = k/m` | `coverValue_card_le` | `Covering.lean` |
| Cor 4.4: `𝒞 = 𝒟_k` gives `L = 1 - k/m` and `R_n → 1 - k/m` | `limit_of_family_D` | `Corollaries.lean` |
| Cor 4.4(b),(c): bounds `L ≤ 1 - 1/m`; `R_n ≤ 1 - k/m` when all k-groups are compatible | `limitValue_le_of_singletons`, `marketCost_le_of_groups` | `Corollaries.lean` |
| Cor 4.4(a): every rational in `[0,1]` is `1 - k/m` | `rat_cast_eq_one_sub_div` | `Covering.lean` |
| Example 3.5: `R_1 = 3/28` (and `1/16` in the reverse direction) | `cost_leading`, `eta_leading`, `cost_reverse` | `LeadingExample.lean` |
| Example 3.5: each firm is compatible alone, the pair is not | `compatible_leading_singleton`, `not_compatible_leading_pair` | `LeadingCompat.lean` |
| Example 3.5: `L = 1/2` and `R_n → 1/2` | `limitValue_leading`, `tendsto_marketCost_leading` | `LeadingLimit.lean` |
| Thm 4.3: full support of the perturbation | `source_pos`, `target_pos`, `perturbed_pos` | `Realization.lean` |
| Thm 4.3: projected laws (eq. 4.1) | `marginal_perturbed`, `marginal_target_eq_of_mem`, `marginal_target_ne_of_mem_minimalOut`, `target_accuracy` | `Realization.lean` |
| Thm 4.3: same prior and TV distance `O(ε)` | `source_prior_eq_target_prior`, `tv_source_target_le'` | `Realization.lean` |
| Example 4.6: five-cycle covering value `2/5` | `coverValue_fiveCycle` | `Covering.lean` |
| Prop 5.2: payments lie in `[0,1]` | `Brier.payment_nonneg`, `Brier.payment_le_one` | `Contracts.lean` |
| Prop 5.2(i): truthful reports are strictly optimal, with margin `κ/n³` | `Brier.truthful_strict_margin`, `Brier.truthful_optimal`, `Brier.truthful_unique`, `Brier.isOptimal_iff` | `Contracts.lean` |

## Results not formalized

Appendix C says the following have paper proofs only, and they are not formalized here:
- The realization theorem as a whole (Theorem 4.3): the step from projected laws to the exact
  compatibility family, which needs Lemma 4.2(b) for general `m`.
- Asymptotic attainment by the contracts of Section 5.
- Section 6.
- Theorem 7.1.
- The computer-certified values `R_2`, `R_3`, `R_4` and the five-cycle value `R_1 = 9/4720`.

`scripts/gen_leading_lower.py` generates the dual certificate used in `LeadingExample.lean`.
