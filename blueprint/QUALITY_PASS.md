# Quality pass (Tau Ceti filters)

Final pass (25 December 2026) on the finished formalization, with the criteria of `GUIDE_quality.md`, by four agents, one for each group of files, and
by the coordinator after the merges. The complete formalization before the pass is the tag `proved` (10024 lines).

## Mechanical checks on the final code
* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `PercolationDiffusion/` (`grep`).
* The axioms of the 20 main theorems are `propext`, `Classical.choice` and `Quot.sound` (`#print axioms`).
* `scripts/lbuild PercolationDiffusion`: no errors, no warnings, with the Mathlib standard linter set.
* `#lint in PercolationDiffusion` (14 linters): 0 errors in 467 declarations and 397 automatically generated ones.
* `linter.flexible`, switched on for one full build: no warnings. (A deliberate violation in one file was reported.)
* 23 files, 10377 lines, at most 100 characters in a line. The longest proofs are `exists_mul_le_lintegral_capacity` and `exists_tsum_mul_lt_harmonic`, 85 lines each. Before the pass
  19 proofs had more than 100 lines, the longest one 196.
* `scripts/check_statements.py scaffold-reviewed`: no public statement changed since the reviews. `scripts/check_binders.py`: 0 binders to review.
* `scripts/NatBinders.lean`: in the 20 main statements and in the 45 statements and definitions examined, only dimensions and indices are natural numbers.

## Q1. Library duplicates
Now taken from the libraries:
* Capacity: `Measure.toSphere_ne_zero`. Whitney: `measure_interior_of_null_frontier`. CubeEstimate: `TauCeti.volume_real_unitBall_pos`.
* Poisson: `intensity_eq`, `Measure.lintegral_intensity` of Tau Ceti.
* Green, BoundaryDensity: `TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal` (two private copies); `inv_mul_measureReal_ball_pos`; `Metric.measureReal_ball_pos`.
* GreenApprox: `TauCeti.setIntegral_ball_comp_add_right`, `setIntegral_ball_eq_setIntegral_ball_zero_add`, `tendsto_const_mul_nhdsGT_zero`.
* LemmaOneIf: `exists_abs_ballGreenKernel_le`, `locallyIntegrable_newtonianKernel`. TheoremOne: `lintegral_eq_lintegral_toSphere_lintegral_Ioi`.

* RandomSeries: `exists_colouring` from the Tau Ceti theorem `SimpleGraph.colorable_succ_of_forall_exists_card_le` (the first search had missed it).

Kept after a search without result: among others `measure_tsum_ne_top_eq_zero_or_one`, `exists_weak_limit`, `contDiff_laplacian`, `dist_le_sqrt_mul_of_forall_abs_le`.
`exact?` ended with a timeout for six statements, so for these the search is not a proof of absence. `Poisson.measure_apply_ne_zero` has a version in `Poisson/Laplace` of Tau Ceti, a module that is not
compiled in the common store. A few private helpers of `LemmaOneIf.lean` were not searched one by one.

## Q2. Project duplicates
* Stated once for a general open set, for the ball and for Section 5: `exists_superharmonicOn_of_harmonicMeasure_lt`, `SuperharmonicOn.harmonicMeasure_lt_one` (Bridge);
  `IsPoissonProcess.aemeasurable_capacity_archipelago`, `isOpen_diff_archipelago_of_hatSet_subset` (RandomCapacity).
* Shared: the cut-offs `bump` (LimitMeasure) and `cubeCutoff` (LemmaOne), `continuousOn_cut_mul_kernel`, `integrable_of_continuousOn_ball`, `mul_quotientKernel_nonneg` (LimitMeasure),
  `SuperharmonicOn.exists_harmonicOnNhd_ball_le` (SuperharmonicTools), `convex_cube`, `volume_cube`, `corner_mem_cube`, `exists_mem_cube_dist_le_of_mem_fatCube` (Whitney),
  `mem_archipelago_iff` (RandomCapacity), `rpow_neg_inv_mul_rpow_one_sub_pow` (Capacity).
* Similar but kept apart, because the kernels or the scales differ: the chains of balls of `Admissible` and `SpaceAdmissible`; the potentials of the cubes, and the bounds of capacities by
  `∫ χ/(1-|y|) dΛ`, of `LemmaOneIf`, `LemmaOne` and `SpaceWiener`; the comparisons term by term of `PropositionOne` and `SpaceTheorem`.

## Q3. Hypotheses and imports
Unused hypotheses of private lemmas and unused imports were removed. Kept, because the statements were frozen after the reviews: `χ ≤ 1` in `IsLimitMeasure.capacity_le`, and `3 ≤ d` in
`isProbabilityMeasure_sphereMeasure` (`d ≠ 0` is enough).

## Q4–Q6
Long proofs were split into named private lemmas that are steps of the blueprint. Module docstrings say what is proved, with the reference to the paper. The documents `M01`–`M11` have sections
"Implementation notes" with the differences between the written and the formal proofs.
