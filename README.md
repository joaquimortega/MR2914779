# Formalization of Carroll–O'Donovan–Ortega-Cerdà, *On Lundh's percolation diffusion* (2012)

A Lean 4 / Mathlib formalization of

> T. Carroll, J. O'Donovan, J. Ortega-Cerdà, *On Lundh's percolation diffusion*, Stochastic Process. Appl. **122** (2012), 1988–1997. MR2914779.

Page and formula numbers are those of the journal. The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

Obstacles are closed balls `B̄(p, φ(p))` in the unit ball of `ℝᵈ`, `d ≥ 3`; the centres `p` are the points of a Poisson process with mean measure `ν(x) dx`. The archipelago of obstacles is
*avoidable* if Brownian motion, from some point of the ball, reaches the sphere with positive probability before it hits an obstacle. There is *percolation diffusion* if this happens for a set of
configurations of positive probability.

| Paper | Lean (namespace `PD`) |
|---|---|
| **Theorem 1** (p. 1990): percolation diffusion iff the Poisson balayage (9) is finite on a set of positive measure of the sphere; then the archipelago is avoidable almost surely | `theorem1` |
| Theorem 1, with "bounded" instead of "finite" | `theorem1_bounded` |
| **Corollary 1** (p. 1990): the radial case, `∫₀¹ (1-t) φ(t)^(d-2) ν(t) dt < ∞` | `corollary1` |
| Lundh's case `φ(t) = c(1-t)`, (11) | `corollary1_lundh` |
| (12), p. 1991: percolation diffusion with infinitely many obstacles; Lundh's remark is not correct | `percolation_with_infinitely_many_obstacles` |
| **Lemma 1** (p. 1992): a relatively closed set is avoidable iff its Wiener-type series is finite on a set of positive measure of the sphere | `lemma1` |
| Lemma 2 (p. 1992): the zero–one law | `lemma2` |
| **Lemma 3** (p. 1993): `𝔼[cap(A_𝒫 ∩ Q)] ∼ φ(x)^(d-2) μ(Q)` | `lemma3` |
| **Proposition 1** (p. 1992): the expected value of the series is comparable with the balayage | `proposition1` |
| Lemma 4 (p. 1995) | `lemma4` |
| (18): quasi-additivity of capacity (Aikawa–Borichev) for balls | `exists_mul_tsum_le_capacity_iUnion_ball` |
| **Section 5**: the criterion in space (23), in general and in the radial case | `percolation_in_space`, `percolation_in_space_radial` |
| Section 5: Wiener criterion at infinity (21); (22); (23) | `avoidableInSpace_iff`, `AdmissibleInSpace.lintegral_capacity`, `AdmissibleInSpace.lintegral_wienerSeries` |
| Capacity of a ball, scaling; existence of a Whitney decomposition and of the Poisson process | `capacity_closedBall`, `capacity_smul`, `exists_isWhitney`, `exists_isPoissonProcess` |

All definitions used in these statements are in [`PercolationDiffusion/Defs.lean`](PercolationDiffusion/Defs.lean), which imports only Mathlib. No result from the literature is assumed: the results that the paper quotes
(Lemma 1 from Aikawa and Gardiner–Ghergu, the quasi-additivity (18), the criterion of Kolmogorov, the Wiener criterion at infinity) are proved.

**How the notions are defined**
- *Avoidable* is defined by harmonic measure, as in the paper; harmonic measure is defined by the method of Perron, Wiener and Brelot. That it is the hitting probability of Brownian motion is
  proved in the formalization of MR2297888 for locally finite families of balls in the whole space. It is not repeated here, and it is not formalized for obstacles in the unit ball.
- *Capacity* is defined by the dual formula, the infimum of the masses of the measures with potential at least `1` on the set. Its equality with the other definitions of Newtonian capacity is classical and is not formalized.
- *Percolation diffusion* means that the event has nonzero outer probability. The measurability of the event is not proved; by Theorem 1 it contains an event of probability `1` or it is a null set.
- When the complement of the obstacles is connected, avoidability does not depend on the starting point (p. 1990): `harmonicMeasure_lt_one_of_isPreconnected`.

**Not formalized**
- Theorem A (p. 1989), on deterministic configurations: it is quoted as background and is not used.
- Minimal thinness, and Aikawa's criterion at one point of the sphere. Lemmas 1, 2 and 4 are stated with the series `W(A, τ)`, which is what the proofs use.
- The remarks of p. 1991 on the intensity `(1-t)^(-d)` and on the agreement with the deterministic case.

## What the formalization found

Theorem 1, Corollary 1, Proposition 1 and the lemmas are correct. [`NOTEBOOK.md`](NOTEBOOK.md) has the full list; the main points:

- **The criterion of Section 5 is false as printed** (Correction 6): with `φ(x) = (1+|x|)²`, `ν(x) = (1+|x|)^(2-2d)` there are almost surely finitely many obstacles, but the integral (23) diverges. (Checked by hand, not in Lean.) An assumption like (6)
  repairs it: `φ(x) ≤ c|x| + b` with `c < 1`.
- **A gap in the lower bound of Lemma 3** (Correction 1): the number `N` of subdivisions of a cube can be `0`, for example in Lundh's case with `c > 0.0126` and `d = 3`. Smaller balls repair it.
- **Independence** (Correction 4): Lemmas 2 and 4 need that the restrictions of the process to disjoint sets are independent, not only the numbers of points.
- **Lemma 1** has a new proof, with limits of Green potentials and differentiation of measures on the sphere, without minimal thinness.

A corrected version of the paper is [`fixed/percolation_diffusion_fixed.pdf`](fixed/percolation_diffusion_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, and have no hypothesis from the literature. The 20 theorems of
[`comparator/challenge.json`](comparator/challenge.json) are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`PercolationDiffusionChallenge.lean`](PercolationDiffusionChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library (10388 lines, 23 files) builds without warnings with the Mathlib standard
linter set, and `#lint` reports no error; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (Poisson point processes, Green function of the ball, Newtonian potentials, mean value property), and the library [AnalysisToolkit](https://github.com/joaquimortega/AnalysisToolkit) `v0.4.0` (private repository), which fixes the versions of the other two.

```sh
lake exe cache get
lake build PercolationDiffusion   # the Tau Ceti modules used are compiled on the first build
```

## Repository

| Path | Content |
|---|---|
| `PercolationDiffusion/` | the formalization, one file per module (`blueprint/README.md`) |
| `PercolationDiffusionChallenge.lean`, `PercolationDiffusionSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design, one detailed proof document per module, quality pass |
| `reviews/` | three independent reviews of the statements and of the written proofs |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (17 changes; the TeX and the red-marked version are kept locally) |

Made with Claude Code: design and coordination by Claude Opus 5.6, independent reviews by Claude Opus 5.6, implementation by Claude Sonnet 5.6. License: Apache-2.0.
