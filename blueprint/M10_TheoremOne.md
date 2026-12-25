# M10 — Theorem 1 and Corollary 1
File `TheoremOne.lean`. Paper pp. 1995–1996. `W(ω,τ)` = `wienerSeries a ℓ (archipelago … (N ω)) τ` for a Whitney decomposition from `exists_isWhitney`.
**Measurable version.** `W̃(ω,τ) = ∑ₖwₖ(τ)Yₖ(ω)`, `Yₖ` from `exists_independent_groups` (or `capFunctional ∘ N`): measurable on `Ω × 𝕊`; a.s. `W̃(ω,·) = W(ω,·)`. A.s. (regular realisations) `A = A_𝒫 ⊆ 𝔹` and `𝔹 \ A` is open, so `lemma1` holds for `A`.
* `measurable_balayage`: `Measurable.lintegral_prod_right'`; joint measurability of the integrand.
* `ae_avoidable_of_balayage`: `T = {balayage < ∞}`, measurable, `σ(T) > 0`. For `τ ∈ T`: Proposition 1 gives `𝔼W(τ) < ∞`, so `P{W̃(·,τ) = ∞} = 0`. Tonelli for the measurable set `{W̃ = ∞} ∩ (Ω × T)` and `P ⊗ σ`: a.s. `σ{τ ∈ T : W̃(ω,τ) = ∞} = 0`, so `σ{W(ω,·) < ∞} ≥ σ(T) > 0`: avoidable by Lemma 1. (`P` is a probability measure.)
* `PercolationDiffusion.balayage_ne_top`: outer measure of `{Avoidable}` is `≠ 0`; a.s. it is contained in `{ω : σ{W̃(ω,·) < ∞} ≠ 0}`, so this measurable set has positive probability and `(P⊗σ){W̃ < ∞} > 0`. Tonelli: `σ{τ : P{W̃(·,τ) < ∞} > 0} > 0`. For such `τ`: Lemma 2 gives probability `1`, Lemma 4 `𝔼W(τ) < ∞`, Proposition 1 `balayage τ < ∞`.
* `theorem1`: `⇐`: an a.s. event has outer measure `1`. The second part: combine both halves.
* `theorem1_bounded`: `{balayage < ∞} = ⋃ₙ{balayage ≤ n}`.
**`balayage_radial_ne_top_iff`.** Polar coordinates `x = tξ`: `balayage τ = ∫₀¹(1-t²)φ^mν t^(d-1)[∫_S(1-t²)/|tξ-τ|^d dσ(ξ)]dt`. `|tξ-τ| = |tτ-ξ|`, so the bracket is `dσ_d∫P(tτ,ξ)dσ(ξ) = dσ_d`. So `balayage τ = dσ_d∫₀¹(1-t²)t^(d-1)φ₀(t)^mν₀(t)dt`. `1-t ≤ 1-t² ≤ 2(1-t)`. Finite iff (10): `⇐` `t^(d-1) ≤ 1`; `⇒` on `(1/2,1)` `t^(d-1) ≥ 2^(1-d)`; on `(0,1/2)` the integrand of (10) is bounded (`exists_comparable` with `0`: `φ₀(t) ≤ Cφ₀(0)`, `ν₀(t) ≤ Cν₀(0)`).
Measurability of `φ₀`, `ν₀` on `(0,1)`: `φ₀(t) = φ(t e)`, `e` a unit vector.
* `corollary1`: the balayage is finite at all points or at none, `σ(S) > 0`; Theorem 1. `corollary1_lundh`: `(1-t)(c(1-t))^m = c^m(1-t)^(d-1)`; a positive factor does not matter.
**`percolation_with_infinitely_many_obstacles`.** `Admissible`: (5) for `φ = cδ`, `ν = δ^(1-d)`: on `B(x,δ(x)/2)` `δ/2 ≤ δ(y) ≤ 3δ/2`; (6) `c < 1`; (7) `δφ^mν = c^mδδ^(d-2)δ^(1-d) = c^m ≤ c^m/δ`. (10): `∫(1-t)c^m(1-t)^(d-2)(1-t)^(1-d) = c^m < ∞`. So Corollary 1 and Theorem 1. `μ(𝔹) = dσ_d∫₀¹t^(d-1)(1-t)^(1-d)dt = ∞` (`d ≥ 2`; `≥ c∫_{1/2}^1dt/(1-t)`); `lintegral_apply`, and the third clause of the definition of the process.
((12) in the paper is `𝔼[N(𝔹)] = ∞`.)

## Implementation notes
* The measurable version of `W(A_𝒫, τ)` is built from `aemeasurable_capacity`, one cube at a time.
* Both halves of Theorem 1 exchange "for a.e. `ω`" and "for a.e. `τ`" with `Measure.ae_ae_comm`. `balayage_ne_top` is proved by
  contraposition: if the balayage is infinite almost everywhere, then `W = ∞` for almost every `τ`, almost surely.
* Polar coordinates on the ball are the private lemma `lintegral_ball_eq_polar` (from Tau Ceti
  `lintegral_eq_lintegral_toSphere_lintegral_Ioi`), used for the radial balayage and for the infinite expected number of obstacles.
* The measurability of `φ₀`, `ν₀` on `(0,1)` is not needed: `lintegral_const_mul'` and monotonicity suffice for the comparison
  with (10) (private `lintegral_radial_ne_top_iff`).
