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
  states fifteen results in namespace `PrivateForecast.Palomar`. Part 1 repeats, verbatim, the
  statement surface of the companion library (information structures, couplings, games,
  obedience, exact reproduction and the replication cost). Part 2 defines compatibility, the
  covering value, the limit `L` and the n-market and persistent-state laws. Part 3 states the
  results. Part 4 (candidate version 2) defines decision environments, `D_i` and `η^dec`
  and states three results about them.
- `PrivateForecastPalomar/Solution.lean` repeats the Part 2 definitions, identifies them with the library's, and
  proves every advertised statement from the library.
- `comparator.json` lists the fifteen advertised theorems and the permitted axioms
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
| `decisionEnvironments` | revised manuscript, `thm:decision` (main statement, (b), (c)); candidate version 2 |
| `decisionZero` | revised manuscript, `thm:decision`(d); candidate version 2 |
| `agreementExample` | revised manuscript, `ex:agreement`; candidate version 2 |

Version 1 of this formalization is registered as `PALOMAR-2026-12-03-000098` and advertises
the first twelve statements. Those statements are unchanged. The last three are a candidate
for a new version: they pass the local checks below, but they are not registered, and the
registry has not reviewed them.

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
| R₄ = 83457711693/310947966464 | `marketCost_leading_four` | `AppBLeading4.lean`, `AppBLeading4Data.lean` |
| Five-cycle R₁ = 9/4720 | `cost_fiveCycle`, `marketCost_fiveCycle_one` | `AppBFiveCycle.lean` |
| General LP-certificate lemma | `sum_weighted_simError_ge`, `le_eta_of_certificate` | `AppBCertificate.lean` |

R₄ uses the same certificate scheme. `scripts/appb_exact.py` (standard library only) solves the
symmetry-reduced linear programs exactly, in about 12 minutes for four markets. It expands the
certificates to the full index sets and re-checks them exactly. `scripts/appb_gen.py`
regenerates the Lean tables (`leading4` also emits the chunked checks). The kernel checks R₄ on
the full, unreduced index sets: the reduction only shrinks the LP that produces the certificate.
To keep the kernel's memory bounded, the R₄ checks are split into one declaration per state,
and the kernel bounds into one per player, recommendation and target vector.

### Revised manuscript: additional results by label

This table covers results of the revised manuscript (provenance `PALOMAR-2026-12-03-000098`)
that the paper's verification appendix lists as proved on paper or as mixed. Rows are keyed by
the manuscript's LaTeX labels, which stay fixed across revisions while section numbers move.
Status `Lean` means the statement as written is a Lean declaration. `Partial` means only the
listed parts are. Every listed declaration depends only on `propext`, `Classical.choice` and
`Quot.sound`. All names are in namespace `PrivateForecast`.

| Label | Status | Lean | File |
|---|---|---|---|
| `thm:approx`, fixed game: `max{0, r₀ − 2ε} ≤ r_ε ≤ (1 − ε) r₀`; `r_ε` is the true infimum, attained; `r₀` is exact reproduction | Lean | `Approx.fixed_bounds`, `Approx.approxMinimum_attained`, `Approx.approxMinimum_zero` | `AppCApprox.lean` |
| `thm:approx`, supremum over games and BCE: `max{0, R − 2ε} ≤ R_ε ≤ (1 − ε) R`, `R₀ = R` | Lean | `Approx.approxCost_bounds`, `Approx.approxCost_zero` | `AppCApprox.lean` |
| Existence of a BCE in every finite game (used by the upper bound) | Lean | `BCE.exists_obedient` | `AppCBCE.lean` |
| `ex:approx-upper`: `R_ε = (1 − ε) R` for every ε | Lean | `Approx.UpperExample.approxCost_eq`, `Approx.UpperExample.cost_eq` | `AppCApproxExamples.lean` |
| `rem:approx-constant`: the best universal constant lies in `[1, 2]` | Lean | `Approx.validConstant_two`, `Approx.one_le_of_validConstant` | `AppCApproxExamples.lean` |
| Fixed-game sharpness of the lower bound (`r₀ = 1/4`, `r_ε = 1/4 − 2ε` on `[0, 1/8]`) | Lean | `Approx.ConstantExample.constant_example` | `AppCApproxExamples.lean` |
| `cor:approx-markets`: two-sided bounds; `R_{n,εₙ} → L` when `εₙ → 0`; the leading example at ε = 1/100. No convergence claim at a fixed positive tolerance | Lean | `Approx.approx_markets_bounds`, `Approx.tendsto_approx_markets`, `Approx.leading_approx_one_percent` | `AppCApproxMarkets.lean` |
| `prop:properties`(a), second half (zero cost gives inclusion of BCE outcome sets) | Lean | `Properties.bceOutcomes_subset_of_cost_zero`, `Properties.cost_zero_of_bceOutcomes_subset` | `AppCProperties.lean` |
| `prop:properties`(c) monotonicity under garbling | Lean | `Properties.cost_mono_source`, `Properties.cost_mono_target` | `AppCProperties.lean` |
| `prop:properties`(d) Lipschitz continuity | Lean | `Properties.cost_le_infoTV`, `Properties.abs_cost_sub_le` | `AppCProperties.lean` |
| `prop:properties`(e) convexity in the target and its failure in the source | Lean | `Properties.cost_mix_target_le`, `Properties.SourceExample.not_convex_source` | `AppCProperties.lean` |
| `prop:properties`(f) asymmetry and the symmetrized pseudometric | Lean | `Properties.cost_not_symm`, `Properties.symCost_triangle`, `Properties.symCost_eq_zero_iff` | `AppCProperties.lean` |
| `thm:dual`: every pair `(w, f)` bounds `R` from below (`Dual.dual_le_cost`), and some pair attains `R` (`Dual.exists_dual_eq_cost`, built from `QIS.Duality.strategic_certificate`, which is the attainment direction, not the every-pair bound) | Lean | `Dual.dual_le_cost`, `Dual.exists_dual_eq_cost`, `Dual.dual_form` | `AppCDual.lean` |
| `thm:dual`, the inner minimum over couplings is attained (max–min form) | Lean | `Dual.dualObjective_attained`, `Dual.dual_form_minmax` | `AppCDualAttain.lean` |
| `prop:single`, value-loss form, attained with action set `T` | Lean | `SingleAgentValue.value_loss_le`, `SingleAgentValue.exists_value_loss_eq` | `AppCDual.lean` |
| `thm:price`(a), assembled (strict `< 1 − 1/m` requires `m ≥ 2`) | Lean | `price_of_groups`, `price_of_garblings` | `AppCPrice.lean` |
| `thm:price`(b), assembled for finite blocks | Lean | `price_sharp`, `margAt_power` | `AppCPrice.lean` |
| `def:decision`: decision environments, `D_i`, `η^dec`, `R^dec` | Lean (definitions) | `Decision.BestReply`, `Decision.decRule`, `Decision.decError`, `Decision.etaDec`, `Decision.decCost` | `AppCDecision.lean` |
| `thm:decision`: `R^dec ≤ η^dec`, `R^dec ≤ R`, `D_i ≤ e_i`, and (b) in the form "every coupling reproduces with regret ≤ maxᵢ D_i" | Lean | `Decision.decCost_le_etaDec`, `Decision.decCost_le_cost`, `Decision.decError_le_simError`, `Decision.maximum_rule_le_decError`, `Decision.decRule_obedient` | `AppCDecision.lean` |
| `thm:decision`(d), "if" direction | Lean | `Decision.decCost_eq_zero_of_condIndep` | `AppCDecision.lean` |
| `thm:decision`: `R^dec = η^dec`, and `η^dec ≤ η = R` | Lean | `Decision.decCost_eq_etaDec`, `Decision.decision_theorem` | `AppCDecisionTheorem.lean` |
| `thm:decision`, minimax step: attaining coupling and kernels, one weighted test certifying `η^dec` (via `QIS.Duality.common_test_certificate`, Sion) | Lean | `Decision.decision_certificate`, `Decision.etaDec_attained` | `AppCDecisionDual.lean`, `AppCDecisionTheorem.lean` |
| `thm:decision`, dual form of `D_i` (`eq:dual-D`) with both minima attained | Lean | `Decision.decError_dual`, `Decision.score_sub_le_decError` | `AppCDecisionDual.lean` |
| `thm:decision`(a): `D_i(γ)` is the largest value of the new signal over decision problems with finite `B` and payoffs in `[0, 1]`, attained at `B = Sᵢ × Tᵢ` | Lean | `Decision.decError_isGreatest`, `Decision.infoValue_le_decError` | `AppCDecisionDual.lean` |
| `thm:decision`(b), for a coupling attaining `η^dec` | Lean | `Decision.optimal_coupling_works` | `AppCDecisionTheorem.lean` |
| `thm:decision`(c): attained by the labelled environment with `|Sᵢ|² |Tᵢ|` actions | Lean | `Decision.exists_attaining_environment`, `Decision.card_labelActions`, `Decision.labelled_maximum_ge` | `AppCDecisionTheorem.lean` |
| `thm:decision`(d), both directions (conditional independence in cross-multiplied form, so null signals need no posterior) | Lean | `Decision.etaDec_eq_zero_iff`, `Decision.decCost_eq_zero_iff`, `Decision.quadratic_condIndep` | `AppCDecisionTheorem.lean`, `AppCDecisionDual.lean` |
| `prop:decision-example`: `R^dec = η^dec = 3/64` in both directions, attained at `c = 3/4`; lower bound `3/32·(2c − 1)` for `1/2 ≤ c ≤ 3/4`; strict optimality for `c < 3/4` | Lean | `DecisionExample.decCost_forward`, `DecisionExample.decCost_backward`, `DecisionExample.forward_lower`, `DecisionExample.backward_lower`, `DecisionExample.strict_reply` | `AppCDecisionExample.lean` |
| `prop:competition`(a) equilibrium and strictness | Lean | `Competition.obedient_private`, `Competition.strict_private`, `Competition.obedient_common`, `Competition.strict_common` | `AppCCompetition.lean` |
| `prop:competition`(b) zero cost from private to common forecasts | Lean | `Competition.fixedMinimum_private_to_common` | `AppCCompetition.lean` |
| `prop:competition`(c) least regret exactly `3κ/32`; equals `R(ν, μ) = 1/16` at `κ = 2/3` | Lean | `Competition.fixedMinimum_common_to_private`, `Competition.competition_attains_reverse` | `AppCCompetition.lean` |
| `ex:agreement`: `R^dec = η^dec = 0` via the coupling that keeps all forecasts (signals encoded as pairs of booleans; the player with a single forecast `x`, index `0` in Lean, stores it as `(x, x)`) | Lean | `Agreement.decCost_agreement`, `Agreement.condIndep_keep` | `AppCAgreement.lean` |
| `ex:agreement`: `R = 3/40` exactly (the value `0.075`), so `R > 0 = R^dec` | Lean | `Agreement.cost_agreement`, `Agreement.cost_agreement_pos`, `Agreement.decCost_lt_cost_agreement` (exact rational primal and dual certificates, weights `1/5` and `4/5`, kernel-checked; generated by `scripts/appc_agreement_gen.py`) | `AppCAgreementCost.lean`, `AppCAgreementData.lean` |
| Approximate reproduction, alternative game for the constant example: `r_ε ≥ 1/4 − ε` in the guessing game, hence `R_ε ≥ 1/4 − ε`, strictly above `1/4 − 2ε` for `0 < ε ≤ 1/8` | Lean | `Approx.AlternativeGame.alternative_approxMinimum_ge`, `Approx.AlternativeGame.alternative_approxCost_ge`, `Approx.AlternativeGame.alternative_gt_constant` | `AppCApproxAlternative.lean` |
| `tab:two-firm`, `R₄ = 83457711693/310947966464` | Lean | `marketCost_leading_four` (exact primal and dual certificates, kernel-checked on the full index sets) | `AppBLeading4.lean`, `AppBLeading4Data.lean` |

Remarks:

- Obedience in Lean (`QIS.Game.Obedient`) is interim and the regret of a target rule is ex
  ante over deviations that depend on the player's own new signal and own recommendation.
  `Properties.within_of_obedient` relates the interim and ex-ante forms.
- Decision environments are stated with the payoff `u i θ (a i)` built in (`Decision.decGame`),
  which is the class of games without payoff externalities.
- `prop:additive` already carried the product source-rule hypothesis (`Sec63.additive_games`).
  It was checked against the revised statement and left unchanged.
- Results that remain open are not formalization gaps: the exact best universal constant in
  `R_ε ≥ R − C ε` (only `1 ≤ C ≤ 2` is proved), and the cost over all Bayes correlated
  equilibria of games without payoff externalities (between `R^dec` and `R`).
- The alternative game uses a profile encoding of the constant example's structures (player
  `1`'s empty target signal is the constant `false`), so that the supremum `R_ε` applies; the
  comparison with `ConstantExample` is between the two encodings of the same structures.
