# Notebook: *On Lundh's percolation diffusion* (MR2914779)

Mistakes, clarifications and simplifications found while the paper was formalized. Page numbers are those of the journal. The theorems of the paper are correct; the list says what must be added or changed in statements and proofs.

## Corrections
1. **Lemma 3, lower bound (p. 1994).** The number `N` of subdivisions is defined as an integer part, and it can be `0` when `φ` is not small in comparison with the side of the cube; then there are no cubes `Q''`. *Repair:* use balls of radius `η min_Q φ`, with a small constant `η`; capacity is monotone, and the constants change by `η^(d-2)`.
2. **Lemma 3 and Proposition 1: the constants.** The paper says that they depend only on the dimension. They depend also on the constants in (5), (6) and (7).
3. **(7) is a condition only near the sphere.** The proof of Lemma 3 uses the bound `(1-|x|)² φ^(d-2) ν ≤ M` on all cubes. In the interior it follows from (5), by a chain of balls. In the same way, (5) alone compares only points at distance less than `(1-|x|)/2`; two points of a Whitney cube can be at distance `1-|x|`, and the statement "`φ` is approximately constant on each Whitney cube by (5)" (p. 1993) needs a chain too.
4. **Independence (pp. 1993, 1995).** That the numbers of points in the sets `Q̂ₖ` are independent is not enough: the capacity of `A_𝒫 ∩ Qₖ` depends on the positions of the points. One needs the independence of the *restrictions* of the process to disjoint sets, which holds for a Poisson process.
5. **Section 5, the cubes (p. 1996).** The cube of side `3^j` is divided into `3^d` cubes of side `3^(j-1)`, not into `3^(jd)`.
6. **Section 5, the assumptions.** An analogue of (6) is needed (`φ(x) ≤ c(1+|x|)`, `c < 1`); without it one ball can meet many of the cubes, and the set need not be closed.
7. **Misprints.** (22): `x_k ∈ Q_k` (not `Q`). (23): `W(A_𝒫, ∞)` (not `τ`). (4): `dt` is missing. P. 1994: "if follows" → "it follows".

## Clarifications
1. **Measurability.** `φ` has to be measurable. The capacities `cap(A_𝒫 ∩ Q)` are random variables: they are almost surely equal to a measurable function of the restriction of the process to `Q̂` (`PD.capFunctional`). The paper does not discuss it. The event "avoidable" is not shown to be measurable; percolation means that its outer probability is not `0`, and by Theorem 1 it then contains an event of probability `1`.
2. **Capacity.** It is defined by the dual formula, the infimum of the masses of the measures with potential at least `1` on the set. For compact and for Borel sets it is the usual Newtonian capacity (this equality is classical and is not formalized). The normalization is the one of the paper: a ball of radius `r` has capacity `r^(d-2)`.
3. **Lemma 1** is quoted in the paper. Here it is proved in full, without minimal thinness. Lemmas 2 and 4 are stated with the series `W(A, τ)`; the pointwise criterion of Aikawa (`A` is minimally thin at `τ` if and only if `W(A, τ) < ∞`) is not used and not formalized.
4. **(9) "finite" or "bounded".** The two formulations of Theorem 1 are equivalent because a function that is finite on a set of positive measure is bounded on a smaller one.
5. **Section 5.** The Wiener criterion at infinity is quoted in the paper; here it is proved.

## Changes of the argument
1. **Lemma 1.** The proof is new. (⇐) with Green potentials and the harmonic measure of the set `T`. (⇒) with the limit measure of approximating Green potentials and the differentiation of measures on the sphere.
2. **Lemma 2.** The paper divides the cubes into groups by their positions; here a greedy colouring of the graph "`Q̂ⱼ` meets `Q̂ₖ`" is used. It works for every Whitney decomposition.
