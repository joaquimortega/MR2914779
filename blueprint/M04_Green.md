# M04 — The Green kernel, and superharmonic functions as limits of Green potentials
Files `Green.lean`, `GreenApprox.lean`. Source: Tau Ceti `Analysis/PDE/GreenFunction/Ball`, `GreenFunction/Representation/Ball`, `FundamentalSolution/Euclidean`. 

## Green.lean
**Formula.** `G(x,y) = c_d (a^(-p) - b^(-p))` for `x ≠ y`, with `a = |x-y|²`, `b = |x|²|y|² - 2⟨x,y⟩ + 1`, `p = (d-2)/2`; `b - a = (1-|x|²)(1-|y|²)`. (Tau Ceti has the reflected distance; look for the lemma that expresses `ballGreenCorrector` by it. Check also `y = 0`, where the formula has to hold by continuity or by definition.)
* `newtonConst_pos`: `inv_mul_measureReal_ball_pos`. `newtonianKernel_eq`: `rpow` with exponent `2-d` against `Nat` power; at `x = 0` both sides are `0` (`0^(2-d) = 0` for `2-d ≠ 0`; `(0^(d-2))⁻¹ = 0`).
* `quotientKernel_nonneg`: `0 < a ≤ b`. For `|y| = 1`: `ballPoissonKernel ≥ 0`.
* **Quotient.** For `|x|, |y| < 1`, `x ≠ y`: `G/(1-|y|) = c_d (1+|y|)(1-|x|²) D(a,b)`, `D(a,b) = (a^(-p) - b^(-p))/(b-a)`. For `a, b > 0` put `D(a,b) = p ∫₀¹ (a + t(b-a))^(-p-1) dt`: continuous on `(0,∞)²`, equal to the quotient for `a ≠ b`, and `D(a,a) = p a^(-p-1)`.
  For `|y| = 1`: `a = b`, and `c_d · 2(1-|x|²) · p |x-y|^(-d) = (1-|x|²)/(dσ_d|x-y|^d)` because `c_d(d-2) = 1/(dσ_d)`: the Poisson kernel. So on the set `{|x|<1, |y| ≤ 1, x ≠ y}` the quotient kernel is `c_d(1+|y|)(1-|x|²)D(a,b)`, continuous: `continuousOn_quotientKernel`.
  (Continuity of the parameter integral: `continuous_parametric_intervalIntegral_of_continuous` on a compact neighbourhood, or avoid the integral: `D` is continuous where `a ≠ b` trivially, and at `(a₀,a₀)` by the mean value theorem, `D(a,b) = p ξ^(-p-1)` with `ξ` between `a` and `b`.)
* `exists_quotientKernel_le`: `D(a,b) ≤ p a^(-p-1) = p|x-y|^(-d)`; `(1+|y|)(1-|x|²) ≤ 4(1-|x|)`. `C = 4 c_d p`, `=2/(dσ_d)`.
* `exists_mul_newtonianKernel_le`: `b - a ≥ (1-|x|)(1-|y|) ≥ |x-y|²/κ² = a/κ²`, so `b ≥ (1+κ^(-2))a` and `G ≥ c_d(1 - (1+κ^(-2))^(-p)) a^(-p)`.
* `exists_mul_one_sub_le_ballGreenKernel_zero`: `G(0,y) = c_d(|y|^(2-d) - 1) ≥ c_d (d-2)(1-|y|)` (Bernoulli: `s^(-m) - 1 ≥ m(1-s)` for `0 < s ≤ 1`).
* `greenPotential_properties`: continuity on the closed ball: `continuousOn_integral_ballGreenKernel_mul`; zero on the sphere: `integral_ballGreenKernel_mul_eq_zero_of_norm_eq_one`; sign: kernel and density `≥ 0`; the Laplacian is `-f ≤ 0` (`laplacian_integral_ballGreenKernel_mul`), the potential is `C²` in the ball, and the super-mean value
  property follows from `le_setAverage_ball_of_laplacian_nonneg` applied to minus the potential.
* `exists_le_quotientKernel`: proved by compactness (for M11).
* `ofReal_greenPotential_le` (proved): `G(x,y) ≤ N0(x-y) = c_d|x-y|^(2-d)` for `x ≠ y` (`b ≥ a > 0`... the corrector is `≥ 0`), `{y = x}` is a null set; `ofReal_integral_eq_lintegral_ofReal` (integrable: `f` continuous with compact support, `G ≤ N0` locally integrable).

## GreenApprox.lean (Claim R)
**`exists_superharmonicOn_univ`.** Let `g(x) = |x|^(2-d) - 1` for `x ≠ 0`, `r' = (1+r)/2`. Choose `K > 0` with `K(r'^(2-d) - 1) ≥ 2 + ε`: then `K g ≥ 2 + ε` for `0 < |x| ≤ r'`. Choose `s ∈ (r', 1)` with `K(s^(2-d) - 1) < ε`. Define `w = v + ε` on `|x| ≤ r`, `w = min(v+ε, K g)` on `r < |x| < 1`, `w = K g` for `|x| ≥ 1`.
Then `w = v + ε` on `|x| < r'` (there `Kg > 1+ε ≥ v+ε`) and `w = K g` on `|x| ≥ s`, `|x| < 1`, because `K g < ε ≤ v + ε`. So `w` is superharmonic on the three open sets `{|x| < r'}` (`v + ε`), `{r < |x| < 1}` (minimum of two superharmonic functions; `g` is harmonic off `0`: `harmonicOnNhd_newtonianKernel`, `HarmonicOnNhd.superharmonicOn`), `{|x| > s}` (`K g`),
which cover `ℝᵈ`: `SuperharmonicOn.union` and `congr`.
**`exists_mollification`.** A `ContDiffBump` of Mathlib cannot be used: it is only known to be even, not radial. Take `0 < δ < min(s, 1-s)/2`, `η₀(y) = expNegInvGlue(δ² - |y|²)`, `η = η₀/∫η₀`: smooth (`expNegInvGlue.contDiff`, `contDiff_norm_sq`), `≥ 0`, `> 0` exactly for `|y| < δ`, a function of `|y|`. `g_δ(x) = ∫η(y)w(x+y)dy = ∫η(y-x)w(y)dy`, `t = s + δ`.
Smooth: `w` is continuous. `|g_δ - w| ≤ ε` on the closed ball for small `δ`: uniform continuity on `closedBall 0 2`. *Equality for `|x| ≥ t`*: `h(z) = K(|z|^(2-d) - 1)` is harmonic off `0` (`harmonicOnNhd_newtonianKernel`), `w = h` on `closedBall x δ` (there `|z| ≥ s`), `0 ∉ closedBall x δ`. Polar coordinates (`setIntegral_ball_zero_eq_integral_Ioo`):
`g_δ(x) = ∫₀^δ r^(d-1)η(r)∫_S h(x+rθ)dσ dr`, and `HarmonicOnNhd.integral_toSphere_eq` gives `∫_S h(x+rθ)dσ = σ(S)h(x)`; so `g_δ(x) = h(x)∫η = h(x)`. `Δ g_δ ≤ 0`: the convolution of a superharmonic function with a density has the super-mean-value property for small balls *uniformly*: by the comparison
principle `⨍_{B(x,ρ)} w ≤ w(x)` holds for all `ρ > 0` (`SuperharmonicOn.setAverage_ball_le`), so `⨍_{B(x,ρ)} g_δ ≤ g_δ(x)` by Fubini. A smooth function with `Δ g(x₀) > 0` has `Δ g > 0` near `x₀`, and then `g(x₀) < ⨍` for small balls
(strict form of `le_setAverage_ball_of_laplacian_nonneg`, applied to `g - (c/2d)|x-x₀|²` with `0 < c < Δg` near `x₀`: `g(x₀) ≤ ⨍ g - (c/2d)⨍|x-x₀|² < ⨍ g`). Contradiction.
Look in Tau Ceti and in MR2297888 (`UnavoidableBalls/Regular.lean`, `Kernel.lean`) for mollifications of superharmonic functions before proving this again.
**`eq_greenPotential`.** For `|x| > t`, `g` is equal near `x` to a harmonic function, so `Δ g = 0` there; the support is in `closedBall 0 t`. Let `f = -Δ g`, smooth with compact support in `𝔹`, and `h = g - ∫G(·,y)f(y)dy`: continuous on the closed ball, `0` on the sphere (`g = K(1-1) = 0`), `Δ h = Δ g + f = 0`. `eqOn_closure_of_laplacian_eq_of_eqOn_frontier`.
**`exists_tendsto_greenPotential`.** For `n ∈ ℕ` take `rₙ = 1 - 1/(n+2)`, `εₙ = 1/(n+1)`; `wₙ` from the first statement, `gₙ` from the second with error `εₙ`, `fₙ = -Δ gₙ ≥ 0` (`Δ g` is smooth: `laplacian_eq_iteratedFDeriv_stdOrthonormalBasis`, `ContDiff.sum`, `ContDiff.iteratedFDeriv_right`). For `|x| ≤ r < 1` and `n` with `rₙ ≥ r`: `|G fₙ(x) - v(x)| ≤ |gₙ - wₙ| + εₙ ≤ 2εₙ`.

## Implementation notes
* SIMPLIFICATION (`Green.lean`): no parameter integral for `D(a,b)`. The mean value theorem gives
  `p b^(-p-1) (b-a) ≤ a^(-p) - b^(-p) ≤ p a^(-p-1) (b-a)` for `0 < a ≤ b`, hence on `{|x|<1, |y|≤1, x≠y}` two continuous
  bounds `c_d p (1-|x|²)(1+|y|) b^(-p-1) ≤ K ≤ (same) a^(-p-1)`, equal on `|y| = 1`. Continuity at the sphere is a squeeze;
  the lower bound at `b = 1` gives the estimate for `G(0,y)`.
* SIMPLIFICATION (`Δ g_δ ≤ 0`): no strict mean value inequality with a quadratic. If `Δ g > 0` near `x₀`, then on a small
  ball `g` is subharmonic and superharmonic, so it lies on both sides of the harmonic function with its boundary values;
  hence `g` is harmonic near `x₀`, a contradiction.
* Radiality: the identity `g = h` far from the origin compares the sphere integrals of `η(y) w(x+y)` and `η(y) h(x)` radius by
  radius, so no radial integral of `η` is computed.
* Lemmas of the libraries used in place of own arguments: `inv_mul_measureReal_ball_pos`
  (`newtonConst_pos`), `MeasureTheory.ofReal_integral_le_lintegral_ofReal` (`ofReal_greenPotential_le`).
* `exists_superharmonicOn_univ`: the choice of `K` and `s` is the private lemma
  `exists_profile_constants`.
* `exists_mollification` is assembled from private lemmas on `mollification δ η w`, where `η` is a
  smooth radial probability density (`IsRadialKernel`, `exists_radialKernel`):
  `contDiff_mollification`, `superharmonicOn_mollification` (Fubini),
  `mollification_eq_profile` (mean value property) and `abs_mollification_sub_le`.
* The comparison with the harmonic function in `Δ g_δ ≤ 0` is
  `SuperharmonicOn.exists_harmonicOnNhd_ball_le` of `SuperharmonicTools.lean`.
