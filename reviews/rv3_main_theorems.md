# Referee report rv3: definitions, random series, Theorem 1, Section 5, notebook

Scope: `Defs.lean`; `RandomSeries.lean` + M09; `TheoremOne.lean` + M10; `SpaceWiener.lean`, `SpaceTheorem.lean` + M11; `NOTEBOOK.md`.
The PDF was read page by page (pp. 1988–1997). Lean experiments are in `scratch/rv3/` (`Helpers`, `Newton`, `Interfaces`, `Names`); they elaborate, on top of the `sorry`s of the project.

The files were being edited while I wrote this (another report was being applied): I reviewed the state of commit `ee8c5d6`. The unused `hd` of `exists_independent_groups` and `tsum_mul_capacity_zero_one` (finding 7) is already gone in the working tree.

## Verdicts
| File | Verdict |
|---|---|
| `Defs.lean` | Correct and faithful, except `AdmissibleInSpace.radius_le`, which is too strong (finding 1: change before the freeze) |
| `RandomSeries.lean`, M09 | Statements true, proofs correct. Minor: unused `hd`, page numbers |
| `TheoremOne.lean`, M10 | Statements true and faithful, proofs correct. Minor: redundant `hc` |
| `SpaceWiener.lean`, M11 Part A | Statements true, the new proof is correct. Three steps are not ready for a literal implementer (findings 2–4) |
| `SpaceTheorem.lean`, M11 Part B | Statements true; the proof survives the change of finding 1 with other constants |
| `NOTEBOOK.md` | All listed errata are real. Item 6 is understated, and some items are missing or misdescribed (findings 5, 9–12) |

**No blocker**: I found no false Lean statement. Majors: 1–5. Minors: 6–14.

## Major

### 1. `AdmissibleInSpace.radius_le` (Defs) — hypothesis stronger than the paper and than the proof needs
`∃ c < 1, ∀ x, φ x ≤ c * (1 + ‖x‖)` gives `φ 0 < 1` (checked in Lean: `AdmissibleInSpace.radius_zero_lt_one`). The paper has no such bound, and it is a condition at infinity only.
Example inside the paper's own last remark (`ν` constant, `φ` radial): `ν = 1`, `φ(r) = 5 (1 + r)^(-3)`. It is roughly constant on the cubes and `|x|²φ^(d-2) = O(1)`, but `φ(0) = 5`, so `percolation_in_space_radial` does not apply. Multiplying an admissible `φ` by a constant can destroy admissibility.
**Fix** (Defs):
```lean
  /-- Far from the origin the obstacles are small in comparison with their distance to it. -/
  radius_le : ∃ c < (1 : ℝ), ∃ b : ℝ, ∀ x, φ x ≤ c * ‖x‖ + b
```
(The old condition is the case `b = c`.) **Repaired geometry for M11 Part B**: enlarge to `0 ≤ c < 1`, `0 ≤ b`. Let `p ∈ Q̂_q`, `y ∈ Q_q`, `|p-y| ≤ φ(p) ≤ c|p| + b`, `z` on the segment, `λ = 1+|·|`. Then
`|p-y| ≤ (c+b)λ(p)`; `λ(z) ≥ κλ(p)` with `κ = (1-c)/(1+b)`, because `(1+b)(1+|z|) ≥ 1+b+|z| ≥ 1+(1-c)|p|`; `λ(y) ≤ (2+b)λ(p)`; `|p| ≤ (|y|+b)/(1-c)`.
(The first three are proved in Lean: `weaker_geometry`.) So `exists_comparable` applies with `R = c+b` and this `κ`; `s_q ~ λ(p)`, hence the bounded number of generations, the compact closure of `Q̂_q` and the closedness of the archipelago follow as before.
In (22), lower bound: `φ₀ ≤ B s` with `B = (3/2)√d c + b`, since `s ≥ 1`. The Wiener criterion needs only that `A` is closed. Nothing else uses the field.
Then change the docstring of the structure, NOTEBOOK item 6 and M11, and generate the Challenge file again.

### 2. M11, `newtonianPotential_properties` — cites a module that is not compiled, and exports too little
* `contDiff_…_of_holderWith` and `laplacian_…_of_holderWith` are in `…/Euclidean/Schauder.lean`, which has **no `.olean`** in the shared store; the import fails. They are not needed: the compiled `…/Euclidean/Potential.lean` has `contDiff_newtonianKernel_convolution`, `laplacian_newtonianKernel_convolution` (for `ContDiff ℝ 2` and compact support) and
  `tendsto_newtonianKernel_convolution_cocompact`, which is the limit at infinity. `convolution_lsmul_swap` identifies the convolution with the integral of the statement.
* The next theorem sums infinitely many of these functions. `SuperharmonicOn` is local (the good radii may depend on `q`), so termwise superharmonicity does **not** pass to the sum. These potentials satisfy the inequality on every ball, by `le_setAverage_ball_of_laplacian_nonneg`; export that.
**Fix**: add the conjunct
```lean
      (∀ x s, 0 < s → ⨍ z in ball x s, (∫ y, newtonianKernel d (z - y) * g y) ≤
        ∫ y, newtonianKernel d (x - y) * g y) ∧
```
All parts are proved in `scratch/rv3/Newton.lean` (`newton'`, and `newton_superharmonicOn` for the local form); the code can be copied.

### 3. M11, `avoidableInSpace_of_wienerSeries` — "locally uniform convergence: `v` is superharmonic" is a gap
Same reason as in 2. M05 mentions the difficulty for the ball; M11 does not, and no Lean statement exists for either.
**Fix**: add one public lemma to `Superharmonic.lean`, for M05 and M11 (proved in `scratch/rv3/Helpers.lean`):
```lean
theorem superharmonicOn_tsum {ι : Type*} [Countable ι] {k : ι → Space d → ℝ} (hU : IsOpen U)
    (hk : ∀ n, ContinuousOn (k n) U)
    (hav : ∀ n x s, 0 < s → closedBall x s ⊆ U → ⨍ y in ball x s, k n y ≤ k n x)
    (hs : ∀ x s, closedBall x s ⊆ U →
      ∃ u : ι → ℝ, Summable u ∧ ∀ n, ∀ y ∈ closedBall x s, |k n y| ≤ u n) :
    SuperharmonicOn (fun x ↦ ∑' n, k n x) U
```
In M11: `r = |x|+s`; `u_q = 2^(d-2) p_q(0)` if `s_q ≥ 8r`, and the maximum of `p_q` on the closed ball for the finitely many others.
*M05 needs the same export*: `greenPotential_properties` (`Green.lean`) gives only the local `SuperharmonicOn`, so `hav` cannot be supplied. Add the conjunct (from `laplacian_integral_ballGreenKernel_mul` and `contDiffOn_integral_ballGreenKernel_mul`; not proved by me):
```lean
      (∀ x s, 0 < s → closedBall x s ⊆ ball 0 1 →
        ⨍ z in ball x s, (∫ y, ballGreenKernel d z y * f y) ≤ ∫ y, ballGreenKernel d x y * f y) ∧
```
*Outside my part:* `exists_mollification` (M04) needs the inequality on all balls for a general continuous superharmonic `w`, where there is no Laplacian. So a public `SuperharmonicOn.setAverage_ball_le` (`0 < s`, `closedBall x s ⊆ U`, `U` open, `d ≠ 0`; proof by comparison with the Poisson integral on each smaller sphere) is needed there in any case. If it is stated in `Superharmonic.lean`, the extra conjuncts of 2 and 3 are optional.
*Simplification.* The point with `v < 1` does not need `integral_sphere_le` and a rescaling: `exists_mem_sphere_forall_sum_le` (already proved in `Superharmonic.lean`), applied to the tail `q ∉ F` and `T = R`, gives `x` with `|x| = R` at which all partial sums of the tail are `≤ ∑_{q∉F} p_q(0) < 1/4`.

### 4. M11, `AvoidableInSpace.wienerSeries_ne_top` — two auxiliary facts without a statement
* *Claim 1, case `|y| > 3/4`* depends on a private formula "if the implementer of M04 exports" it, and the text breaks off ("`a, b ≤ 9`…"). It follows from the exported statements by compactness: `quotientKernel` is continuous on `{|x| ≤ 1/2, 3/4 ≤ |y| ≤ 1}` (`continuousOn_quotientKernel`) and positive there (`ballPoissonKernel_pos` if `|y| = 1`;
  `exists_mul_newtonianKernel_le` with `κ = |x-y|/(1-|x|) + |x-y|/(1-|y|)` if `|y| < 1`). **Add** to `Green.lean` (proved in `Helpers.lean`):
```lean
theorem exists_le_quotientKernel (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Space d, ‖x‖ ≤ 1 / 2 → 3 / 4 ≤ ‖y‖ → ‖y‖ ≤ 1 →
      c ≤ quotientKernel d x y
```
* *Scaling.* `v(R·)` superharmonic is used with no lemma. **Add** to `Superharmonic.lean` (proved in `Helpers.lean`, with `Measure.setIntegral_comp_smul_of_pos`):
```lean
theorem SuperharmonicOn.comp_smul (hv : SuperharmonicOn v univ) {R : ℝ} (hR : 0 < R) :
    SuperharmonicOn (fun x ↦ v (R • x)) univ
```
  Say also that `R⁻¹ • cube a s = cube (R⁻¹ • a) (R⁻¹ * s)` for `R > 0`; it is used for `Q_q` and for the cut-off.

### 5. NOTEBOOK, Corrections 6 and the opening sentence — the criterion of Section 5 is false as printed
Item 6 says only that a ball can meet many cubes and that the set need not be closed. More is true. Take `φ = (1+|x|)²`, `ν = (1+|x|)^(2-2d)`: both are roughly constant on the cubes and `|x|²φ^(d-2)ν = O(1)`. `μ(ℝᵈ) ~ ∫r^(1-d)dr < ∞`, so a.s. there are finitely many obstacles and the archipelago is avoidable; but (23) is `~ ∫r^(d-1)r^(-d)dr = ∫dr/r = ∞`.
So the criterion fails without an analogue of (6). **Fix**: put this example in item 6 (with the condition of finding 1), and change the opening sentence to "Theorem 1 and Corollary 1 are correct; the criterion of Section 5 needs one more assumption (item 6)."

## Minor

6. **`AdmissibleInSpace.comparable`, central cube.** M11 says that the condition "says the same" as the paper. It also controls `φ`, `ν` on the open cube `C₀`, about which the paper says nothing. Something is needed there. Example: `φ = 1/2`, and `ν = 1` on `C₀`, `ν = 0` elsewhere; `ν` is constant on every (closed) cube `Q_q`, and `radius_le` holds. Obstacles with centres in `C₀` meet the adjacent cubes with positive probability, so the left side of (22) is positive, but `μ(Q_q) = 0`; for `d = 3, 4` the integral in (23) is `0` (`C₀ ⊆ 𝔹`), but `𝔼W > 0`.
   Keep the Lean field; say this in the docstring and in NOTEBOOK item 6.
7. **Unused or redundant hypotheses** (traced through the written proofs; not tested by a full proof):
   * `SuperharmonicOn.exists_shell_lt`: `h0` is not used. Remove it.
   * `AvoidableInSpace.exists_superharmonicOn`: `hd : d ≠ 0` is not used (the twin in `Bridge.lean` has none). Remove it.
   * `exists_independent_groups`, `tsum_mul_capacity_zero_one`: `hd : 3 ≤ d` is not used. Remove it (it is needed in `exists_term_le`, `lemma2`, `lemma4`).
   * `corollary1_lundh`: `hc : 0 < c` follows from `h.radius_pos` at `0` (Lean: `lundh_c_pos`). Remove it. `hc` in `percolation_in_space_radial` and `hc`, `hc1` in `percolation_with_infinitely_many_obstacles` are needed.
8. **M09, wording.** "relation `r j k := j ≠ k`-free" is unreadable: write `r j k := (Q̂ⱼ ∩ Q̂ₖ).Nonempty` (`j = k` allowed; it is counted in `hn`). Three-series theorem: `c = B + 1`; `truncate c Yₖ = Yₖ`. `ENNReal.tsum_fiberwise` and `ENNReal.tsum_sigma'` are deprecated: use `tsum_fiberwise`, `tsum_sigma'`.
9. **Page numbers.** Lemma 2 is on p. **1992**, not 1993 (NOTEBOOK item 4, README, M09). Theorem 1, Corollary 1, (10) and (11) are on p. **1990** and (12) on p. 1991 (README: "pp. 1991, …"). Proposition 1 is stated on p. 1992 (README: "1993–1995").
10. **NOTEBOOK, missing errata.**
    * P. 1992, proof of Lemma 2: "`μ(Q̂ₖ)` and `μ(Q̂ⱼ)` are independent": `μ` is the (deterministic) mean measure; it should be `N`. Add to item 4.
    * P. 1994: "Let `φ₀` be the *minimum* of `φ` on `Q`": `φ` is not assumed continuous; it should be the infimum, which is positive by (5).
    * P. 1990: "`Ω_𝒫` is an open subset": only almost surely (for locally finite realisations).
11. **NOTEBOOK, item 1 can be stronger.** With the formula of p. 1994, `N ≥ 1` only if `φ₀/ℓ(Q) ≤ 0.0218` (`d = 3`), `0.0694` (`d = 4`), `0.1009` (`d = 5`). As `1-|x| ≥ √d ℓ` on `Q`, in Lundh's case `φ = c(1-|x|)` one has `N = 0` on **every** Whitney cube as soon as `c > 0.0126` (`d = 3`). So the printed proof does not cover the model case.
12. **NOTEBOOK, Changes 2 misdescribes the paper.** The paper does not divide the cubes "by their positions": it says that the partition is possible, because the Whitney distance is bounded, and gives no construction. Write: "The paper asserts that the partition exists; a greedy colouring gives it."
13. **Results of the paper without a Lean statement.** Theorem A (quoted); Aikawa's pointwise criterion and the set (14) (NOTEBOOK, Clarification 3, says so); `𝔼N(Q) ~ const` for `ν = (1-t)^(-d)` and the agreement of (4) with (10) (p. 1991, remarks). Only the second is recorded. Add one line on Theorem A and on the remarks.
    The remark of p. 1990 on connected `Ω_𝒫` is covered by `harmonicMeasure_lt_one_of_isPreconnected`; say so in the README.
14. **M11, end of Claim 2.** Say why the integrals are finite: `ψ_η K(z',·)` and `(1-χ)K(x,·)` are continuous on the closed ball, hence bounded, and `Λ_R` is finite and carried by the closed ball (this also gives `|y| ≤ 1` in Claim 1).

## Checked and found right
**Defs.** Harmonic measure: the set of the infimum is not empty (`v = 1`) and is bounded below on `D \ A`; `A = ∅` gives `0`; on `𝕊` the condition `v ≥ 0` is the boundary value `0`; bounded components closed off by `A` have harmonic measure `1`; `A = univ` is not avoidable. `IsPoissonProcess` is word for word the definition of Tau Ceti; `n = 0` or `1` forces a probability measure.
`Admissible`: (5), (6), (7) as printed; `comap norm (𝓝[<] 1)` is `|x| → 1⁻`. Balayage: the exponents of (9). Capacity: `⊤`, infinite measures and the normalization `r^(d-2)`. Whitney cubes: `dist(Q,𝕊) = min_Q(1-|x|)`. (13) and (21) with the right weights. `spaceCorner`: centre `3^j(m-1)`, side `3^j`; for fixed `j` the cubes fill the shell, and all together `ℝᵈ \ C₀`. `d - 2` is harmless for `d ≥ 3`.
**Percolation as outer measure.** If the outer probability is `0`, a.s. the set is unavoidable; otherwise a.s. avoidable. So the choice of outer measure does not affect Theorem 1.
**M09.** Colouring (with `j = k` counted). Zero-one law: empty and finite `ι`, and `P` is a probability measure (`iIndepFun.isProbabilityMeasure`); finite terms are needed and assumed. `exists_term_le`: the bound is `1/d`. `w k = ⊤` with `cap Qₖ = 0`: the term is `0`, as `cap(A∩Qₖ) ≤ cap Qₖ`. Events are a.s. equal to measurable ones, so `P` of the non-measurable set is right. `iIndepFun_restrict` holds for every index type.
**M10.** Both Fubini steps: `W̃` is jointly measurable, `T` is measurable, and in the second half the outer measure is used only through an a.s. inclusion in a measurable event. Polar coordinates, total mass `dσ_d`, `∫P = 1`; near `t = 0` (10) is bounded by (5). Values of `φ₀`, `ν₀` outside `[0,1)` do not matter; they are measurable on `(0,1)` through `t ↦ φ(te)`. Lundh's case, and (5), (6), (7), (10), (12) for `ν = (1-t)^(1-d)`.
In Lean (`Interfaces.lean`): `theorem1` follows from its two halves, and `corollary1` from `theorem1` and `balayage_radial_ne_top_iff`, so these interfaces are sufficient.
**M11, Part A, line by line.** `s_q/2 ≤ |x| ≤ (3/2)√d s_q` on `Q_q`, `s_q/4 ≤ |y| ≤ 2√d s_q` on `Q*_q`. (⇐) `p_q(0) ≤ C s_q^(2-d) t_q` and the factor `2^(d-2)`. (⇒) Claim 1 (also tested numerically for `d = 3, 5`, `ℓ` from `10⁻¹` to `10⁻⁴`: the ratio stays bounded). Claim 2: `|z'| ≤ 1/(4√d)`, `|x| ≤ 3/16`; `C` depends on `d` only and `j₀` not on `R`; `integral_le` is applied only to `ψ` that vanish near the pole (`z'`, then `0`);
`measure_singleton` needs `v_R ≤ 1`, which holds. The scaling `s_q^(2-d) cap(A∩Q_q) = ℓ^(2-d) cap(R⁻¹(A∩Q_q))`. The final bound is `C''v_R(0) = C''v(0)`, independent of `R` and `J`.
**M11, Part B.** Chains; (22); (23), including the cubes with `j = 0` (half of each is outside `𝔹`) and, for `d ≥ 5`, the part of `C₀` outside `𝔹`; the zero-one law on the reindexed family; polar coordinates with `r^(2-d) r^(d-1) = r`.
Universe levels: the constants are for each universe of sample spaces; the theorems for `Type*` use the instance of their own universe.
**NOTEBOOK.** Corrections 1–7 agree with the pages (missing `dt` in (4); "if follows", p. 1994; `x_k ∈ Q` in (22); `τ` in (23); `3^(jd)`, p. 1996); see 5, 6, 9–11 for what to add.
**Library names of M09–M11.** All those checked exist with the assumed hypotheses (`Names.lean`), except for the module in finding 2 and the two deprecations in finding 8.

## Not checked
The proofs of M01–M08 (only their statements were read, as they are used here); the quoted literature ([1], [8], [10]); the classical equality of the dual capacity with the Newtonian capacity (known, not formalized). Finding 7 is by reading. The repaired Part B is checked on paper; only its geometry is checked in Lean.
