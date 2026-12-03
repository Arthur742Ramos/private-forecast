# The incentive cost of correlated forecasts — Lean formalization

This is a Lean 4 / Mathlib formalization of *The Incentive Cost of Correlated Forecasts:
Reproducing Bayes Correlated Equilibrium Outcomes across Independent Markets* (earlier title:
*Private Forecasts across Independent Markets*). It builds on the companion library
[quantitative-individual-sufficiency-lean](https://github.com/Arthur742Ramos/quantitative-individual-sufficiency-lean)
at commit `cd4a67a`. That library proves Theorem 2.3 (`QIS.operational_eq_statistical`,
R = η) and supplies the definitions of games, obedience, reproduction and regret.

```bash
lake build
```

## Palomar submission

The repository follows the layout of the
[Palomar starter template](https://github.com/PalomarRegistry/PalomarTemplate).

- `PrivateForecastPalomar/Challenge.lean` is the statement surface a reader audits. It imports only Mathlib and
  states twelve results in namespace `PrivateForecast.Palomar`. Part 1 repeats, verbatim, the
  statement surface of the companion library (information structures, couplings, games,
  obedience, exact reproduction and the replication cost). Part 2 defines compatibility, the
  covering value, the limit `L` and the n-market and persistent-state laws. Part 3 states the
  results.
- `PrivateForecastPalomar/Solution.lean` repeats the Part 2 definitions, identifies them with the library's, and
  proves every advertised statement from the library.
- `comparator.json` lists the twelve advertised theorems and the permitted axioms
  (`propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml` records the description, sources, scope, automation disclosure,
  fidelity notes and the alignment of each advertised statement with the paper.
- `docbuild/` is the nested doc-gen4 project, and `.github/workflows/ci.yml` builds the
  project and the documentation and runs the checks below.

| Advertised statement | Paper |
|---|---|
| `marketPower_exists` | §2.3, the n-market law exists |
| `independentMarketLimit` | Theorem 3.2 |
| `twoPlayerTrichotomy` | Corollary 3.3 |
| `leadingExample` | Example 3.5, Remark 2.4(b), Appendix B (R₁, R₂, R₃, reverse cost, limit) |
| `realization` | Theorem 4.3 |
| `limitSpectrum` | Corollary 4.4(a), (b) |
| `auditSharpness` | Corollary 4.4(c) |
| `brierContract_exists`, `brierContract` | Proposition 5.2 |
| `additiveGames` | Proposition 6.4 |
| `persistentState` | Theorem 7.1 |
| `leadingExamplePersistent` | §7, leading example |

Checks to run before submitting (Linux, with `bwrap` installed for the comparator sandbox):

```bash
python3 scripts/check-lean-sources.py
```

```bash
lake build
```

```bash
(cd docbuild && lake build PrivateForecast:docs Challenge:docs Solution:docs)
```

```bash
ruby scripts/validate-formalization.rb
```

```bash
./scripts/verify-comparator.sh
```

The last command runs `lake comparator` with Lean's kernel and the toolchain's independent
kernels nanoda and con-ron, as Palomar does. The three scripts are copied from the Palomar
template. To submit, read the
[Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
then open the [submission form](https://submit.palomar-registry.org/) with the full
40-character SHA of the commit to submit.

- The toolchain is `leanprover/lean4:v4.35.0`.
- Every Lean file uses the module system. The library and `PrivateForecastPalomar/Solution.lean` contain no `sorry`, no
  `native_decide` and no custom axioms; the only `sorry`s are the deliberate statement-only ones
  in `PrivateForecastPalomar/Challenge.lean`. Every main theorem depends only on `propext`, `Classical.choice` and
  `Quot.sound`.
- The finite certificates of Appendix B are checked by `decide +kernel` on rational arithmetic,
  which adds no axioms.

`paper/` holds the LaTeX source of the paper (build with `latexmk -pdf main.tex`) and a
compiled `main.pdf`. `paper/REVISIONS.md` records the text changes made after the formalization.

## Paper results and Lean declarations

All names are in namespace `PrivateForecast`.

### Section 2

| Paper | Lean | File |
|---|---|---|
| Definitions: R, η, eᵢ, compatibility, β, L, Rₙ | `cost`, `eta`, `simError`, `Compatible`, `coverValue`, `limitValue`, `marketCost` | `Defs.lean` |
| Theorem 2.3 (R = η) | `QIS.operational_eq_statistical` (companion library) | — |
| Remark 2.4(a): R = 0 iff individually sufficient | `cost_eq_zero_iff` | `Sec23Product.lean` |
| Remark 2.4(b): asymmetry 3/28 vs 1/16 | `cost_leading`, `cost_reverse` | `LeadingExample.lean` |
| Remark 2.4(c): triangle inequality | `cost_triangle` | `Sec23Product.lean` |
| Lemma 2.5 (two factors, blocks, monotonicity, Rₙ ≤ 1−(1−R₁)ⁿ) | `cost_product_bounds`, `marketCost_succ_bounds`, `marketCost_mono`, `marketCost_le_one_sub_pow`; relabelling invariance `cost_relabel` | `Sec23Product.lean` |

### Section 3

| Paper | Lean | File |
|---|---|---|
| §3.1: ∅ ∈ C, C downward closed | `compatible_empty`, `compatible_mono` | `UpperBound.lean`, `Corollaries.lean` |
| §3.1: singleton compatible iff garbling | `compatible_singleton_iff`, `compatible_singletons_of_ownLaw_eq` | `Sec23Compat.lean` |
| §3.1: β is attained; β and L are rational | `exists_optimal_lottery`, `coverValue_rat`, `limitValue_rat` (LP vertex argument: `LP.rat_value_of_isMax`) | `Sec23Cover.lean`, `Sec23LP.lean` |
| §3.1: 1/β is the fractional covering number | `fracCoverNumber_eq`, `coverValue_eq_inv_fracCoverNumber` | `Sec23Cover.lean` |
| Theorem 3.2: Rₙ ≤ L(1 − K⁻ⁿ) | `marketCost_le` | `UpperBound.lean` |
| Theorem 3.2: Rₙ ≥ L − Ce^{−cn} | `marketCost_ge` (core: `exists_threshold`, `exists_large_error`) | `Limit.lean`, `Separation.lean`, `LowerBound.lean` |
| Theorem 3.2: both bounds, Rₙ → L, and Rₙ < L when L > 0 | `independent_market_bounds`, `tendsto_marketCost`, `marketCost_lt_limitValue` | `Limit.lean`, `Sec23Compat.lean` |
| Corollary 3.3 | `two_player_trichotomy`, `two_player_limit_zero/half/one` | `Corollaries.lean` |
| Remark 3.4(b): achievable error vectors | `achievable_of_lottery_maxCard`, `achievable_halfspace`, `achievable_mem_hull` | `Sec23Vectors.lean`, `Sec23Hull.lean` |
| Example 3.5: R₁ = 3/28 | `cost_leading` | `LeadingExample.lean` |
| Example 3.5: C = {∅,{1},{2}}, L = 1/2, Rₙ → 1/2 | `compatible_leading_singleton`, `not_compatible_leading_pair`, `limitValue_leading`, `tendsto_marketCost_leading` | `LeadingCompat.lean`, `LeadingLimit.lean` |
| Table 1 upper bound ½(1 − (5/8)ⁿ) | `marketCost_leading_le` | `Sec6NearPerfect.lean` |

### Section 4

| Paper | Lean | File |
|---|---|---|
| Definition 4.1 | `BinaryForecast` | `Sec4Rigidity.lean` |
| Lemma 4.2(a) | `rigidity_abstract`, `rigidity` | `Sec4Rigidity.lean` |
| Lemma 4.2(b) and gluing | `compatible_iff_margAt_eq`, `compatible_of_margAt_eq` | `Sec4Rigidity.lean` |
| Theorem 4.3 (full support, TV bound, eq. 4.1) | `Realization.source_pos`, `target_pos`, `tv_source_target_le'`, `marginal_perturbed`, `marginal_target_eq_of_mem` | `Realization.lean` |
| Theorem 4.3 (C(µ, ν_ε) = D, binary forecasting) | `Realization.compatible_target_iff`, `Realization.realization`, `Realization.target_binaryForecast` | `Sec4Realization.lean` |
| Corollary 4.4(a): set of limits = ℚ ∩ [0,1]; β(D_k) = k/m | `Realization.limits_rat`, `limitValue_rat`, `limitValue_mem_Icc`, `coverValue_card_le` | `Sec4Limits.lean`, `Sec23Cover.lean`, `Covering.lean` |
| Corollary 4.4(b) | `limitValue_le_of_same_experiments`, `Realization.limits_rat_binary` | `Sec4Limits.lean` |
| Corollary 4.4(c) | `marketCost_le_of_groups`, `Realization.sharp_D` | `Corollaries.lean`, `Sec4Limits.lean` |
| §4.3 network model; Proposition 4.5 | `Network.netSource`, `Network.netTarget`, `Network.network_compatible_iff_isIndepSet`, `limitValue_eq_of_graph`, `fracChromaticNumber` | `Sec4Network.lean`, `Sec23Cover.lean` |
| Example 4.6: χ_f = 5/2, β = 2/5, L = 3/5, Rₙ → 3/5, TV = 189/16384 | `fracCoverNumber_fiveCycle`, `coverValue_fiveCycle`, `Network.fiveCycle_limitValue`, `Network.fiveCycle_tendsto`, `Network.fiveCycle_tv` | `Sec23Cover.lean`, `Covering.lean`, `Sec4FiveCycle.lean` |

### Section 5

| Paper | Lean | File |
|---|---|---|
| Proposition 5.1: game, payments, no externalities, strict optimality | `Sec5.pairGame`, `Sec5.pairPay_mem`, `Sec5.pairGame_no_externalities`, `Sec5.pair_truthful_strict`, `Sec5.pair_obedient` | `Sec5Pair.lean` |
| Proposition 5.1: regret bound and convergence | `Sec5.pair_regret_ge`, `Sec5.pair_regret_ge_paper`, `Sec5.tendsto_pairMinRegret'` | `Sec5Pair.lean`, `GlueSec5.lean` |
| Proposition 5.2(i) | `Brier.payment_nonneg`, `Brier.payment_le_one`, `Brier.truthful_strict_margin`, `Brier.truthful_unique` | `Contracts.lean` |
| Proposition 5.2(ii) | `Sec5.brier_regret_ge`, `Sec5.tendsto_brierMinRegret'` | `Sec5Brier.lean`, `GlueSec5.lean` |

### Section 6

| Paper | Lean | File |
|---|---|---|
| Corollary 6.1: nε² → 0 gives Rₙ → 0 | `Realization.tendsto_marketCost_realization` | `Sec6Small.lean` |
| Corollary 6.1: nε² → ∞ gives Rₙ → L, and the contracts attain it | `Realization.tendsto_marketCost_realization_large`, `Realization.tendsto_pairMinRegret_realization`, `Realization.Delta_realization` | `GlueCor61.lean` |
| Remark 6.2 | `Realization.remark_6_2`, `Realization.remark_6_2_sqrt` | `Sec6Small.lean` |
| Proposition 6.3 | `marketCost_nearPerfect_le`, `marketCost_nearPerfect_ge`, `tendsto_nearPerfect` | `Sec6NearPerfect.lean`, `Sec6NearPerfectLower.lean` |
| Proposition 6.4 | `Sec63.additive_games`, `Sec63.additive_games_of_prior` | `Sec63Additive.lean` |
| Proposition 6.5 | `Sec63.lipschitz_block_games`, `Sec63.lipschitz_gain`, `Sec63.additive_lipschitz` | `Sec63Lipschitz.lean` |

### Section 7

| Paper | Lean | File |
|---|---|---|
| Persistent-state model; ρᵢ | `Persistent.fixPower`, `Persistent.rho`, `Persistent.fixCost` | `Sec7Basic.lean`, `Sec7Theorem.lean` |
| Theorem 7.1 (two-sided) and R^fix_n → max ρᵢ | `Persistent.persistent_bounds`, `Persistent.persistent_abs`, `Persistent.tendsto_fixCost` | `Sec7Theorem.lean` |
| Leading example: R^fix_n → 0 | `Persistent.rho_leading`, `Persistent.tendsto_fixCost_leading` | `Sec7Theorem.lean` |

### Appendix B (exact values)

| Value | Lean | File |
|---|---|---|
| R₁ = 3/28 and reverse 1/16 (Example 3.5) | `cost_leading`, `cost_reverse` | `LeadingExample.lean` |
| R₂ = 39/206 | `marketCost_leading_two` | `AppBLeading2.lean` |
| R₃ = 501541/2126080 | `marketCost_leading_three` | `AppBLeading3.lean` |
| Five-cycle R₁ = 9/4720 | `cost_fiveCycle`, `marketCost_fiveCycle_one` | `AppBFiveCycle.lean` |
| General LP-certificate lemma | `sum_weighted_simError_ge`, `le_eta_of_certificate` | `AppBCertificate.lean` |

R₄ is certified by the exact computations of Appendix B but is not checked in Lean. Its
pointwise checks are about 16 times larger than those for R₃, whose data file already takes about
two minutes to check. `scripts/appb_exact.py` (standard library only) solves the
symmetry-reduced linear programs exactly and re-checks the expanded certificates.
`scripts/appb_gen.py` regenerates the Lean tables.
