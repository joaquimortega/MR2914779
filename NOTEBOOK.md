# Notebook: *On Lundh's percolation diffusion* (MR2914779)

Mistakes, clarifications and simplifications found while the paper was formalized. Page numbers are those of the journal. Theorem 1, Corollary 1, Proposition 1 and the lemmas are correct; the criterion of Section 5 needs one more assumption (Correction 6). The list says what must be added or changed in statements and proofs.

## Corrections
1. **Lemma 3, lower bound (p. 1994).** The number `N` of subdivisions is defined as an integer part, and it can be `0` when `φ` is not small in comparison with the side of the cube; then there are no cubes `Q''`. This is not an exceptional case: `N ≥ 1` only if `φ₀/ℓ(Q) ≤ 0.0218` for `d = 3` (`0.0694` for `d = 4`), so in Lundh's own case, `φ(x) = c(1-|x|)`, `N = 0` on every Whitney cube as soon as `c > 0.0126` (`d = 3`). *Repair:* use balls of radius `η min_Q φ`, with a small constant `η`; capacity is monotone, and the constants change by `η^(d-2)`.
2. **Lemma 3 and Proposition 1: the constants.** The paper says that they depend only on the dimension. They depend also on the constants in (5), (6) and (7).
3. **(7) is a condition only near the sphere.** The proof of Lemma 3 uses the bound `(1-|x|)² φ^(d-2) ν ≤ M` on all cubes. In the interior it follows from (5), by a chain of balls. In the same way, (5) alone compares only points at distance less than `(1-|x|)/2`; two points of a Whitney cube can be at distance `1-|x|`, and the statement "`φ` is approximately constant on each Whitney cube by (5)" (p. 1993) needs a chain too.
4. **Independence (pp. 1992, 1995).** "`μ(Q̂ₖ)` and `μ(Q̂ⱼ)` are independent": `μ` is the mean measure, which is not random; the numbers of points `N(Q̂ₖ)` are meant. And their independence is not enough: the capacity of `A_𝒫 ∩ Qₖ` depends on the positions of the points. One needs the independence of the *restrictions* of the process to disjoint sets, which holds for a Poisson process.
5. **Section 5, the cubes (p. 1996).** The cube of side `3^j` is divided into `3^d` cubes of side `3^(j-1)`, not into `3^(jd)`.
6. **Section 5, the assumptions: the criterion is false as printed.** An analogue of (6) is missing. *Example:* `φ(x) = (1+|x|)²`, `ν(x) = (1+|x|)^(2-2d)`. Both are roughly constant on the cubes and `|x|²φ^(d-2)ν = O(1)`. The mean number of obstacles is `∼ ∫ r^(1-d) dr < ∞`, so almost surely they are finitely many and the archipelago is avoidable; but the integral (23) is `∼ ∫ dr/r = ∞`.
   *Repair:* `φ(x) ≤ c|x| + b` with `c < 1`. Also, `φ` and `ν` must be controlled on the central cube, which the paper leaves out: obstacles with centres there can meet the other cubes. Here (5) is assumed with `1+|x|` in place of `1-|x|`.
7. **Misprints.** (22): `x_k ∈ Q_k` (not `Q`). (23): `W(A_𝒫, ∞)` (not `τ`). (4): `dt` is missing. P. 1994: "if follows" → "it follows"; `φ₀` is the *infimum* of `φ` on `Q` (`φ` need not be continuous; the infimum is positive by (5)).

## Clarifications
1. **Measurability.** `φ` has to be measurable. The capacities `cap(A_𝒫 ∩ Q)` are random variables: they are almost surely equal to a measurable function of the restriction of the process to `Q̂` (`PD.capFunctional`). The paper does not discuss it. The event "avoidable" is not shown to be measurable; percolation means that its outer probability is not `0`, and by Theorem 1 it then contains an event of probability `1`.
2. **Capacity.** It is defined by the dual formula, the infimum of the masses of the measures with potential at least `1` on the set. For compact and for Borel sets it is the usual Newtonian capacity (this equality is classical and is not formalized). The normalization is the one of the paper: a ball of radius `r` has capacity `r^(d-2)`.
3. **Lemma 1** is quoted in the paper. Here it is proved in full, without minimal thinness. Lemmas 2 and 4 are stated with the series `W(A, τ)`; the pointwise criterion of Aikawa (`A` is minimally thin at `τ` if and only if `W(A, τ) < ∞`) is not used and not formalized.
4. **(9) "finite" or "bounded".** The two formulations of Theorem 1 are equivalent because a function that is finite on a set of positive measure is bounded on a smaller one.
5. **Section 5.** The Wiener criterion at infinity is quoted in the paper; here it is proved.
6. **`Ω_𝒫` is open (p. 1990)** almost surely, for the realisations that are locally finite in the ball.
7. **Not formalized:** Theorem A (quoted, deterministic configurations); the remarks of p. 1991 on `ν = (1-t)^(-d)`, `𝔼N(Q) ∼` constant, and on the agreement of (4) and (10).

## Changes of the argument
1. **Lemma 1.** The proof is new. (⇐) with Green potentials and the harmonic measure of the set `T`. (⇒) with the limit measure of approximating Green potentials and the differentiation of measures on the sphere.
2. **Lemma 2.** The paper asserts that the partition of the cubes into groups exists, because the Whitney distance is bounded. Here a greedy colouring of the graph "`Q̂ⱼ` meets `Q̂ₖ`" gives it, for every Whitney decomposition.
