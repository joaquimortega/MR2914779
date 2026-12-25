# M05 — Lemma 1: avoidable sets and the Wiener-type series
Files `LemmaOneIf.lean`, `LimitMeasure.lean`, `BoundaryDensity.lean`, `LemmaOne.lean`. In the paper (p. 1992) Lemma 1 is quoted from Gardiner–Ghergu [8] and Aikawa [1]. Here is a direct proof. It does not use minimal thinness: Aikawa's pointwise criterion is neither used nor proved.

Setting: `A ⊆ 𝔹`, `𝔹 \ A` open. Whitney cubes `Qₖ`, side `ℓₖ`, `√dℓₖ ≤ 1-|x| ≤ 5√dℓₖ` on `Qₖ`; `ρₖ(τ) = dist(τ,Qₖ) ≥ √dℓₖ`; `|x-τ| ≤ 2ρₖ(τ)` on `Qₖ`. `Q*ₖ = fatCube` (distance `≤ ℓₖ/4`). `A ∩ Qₖ = Qₖ \ (𝔹 \ A)` is compact.
`G` Green kernel, `K = quotientKernel`, `P` Poisson kernel with respect to `σ`, `∫P(x,·)dσ = 1`.

## Part 1 (`LemmaOneIf.lean`): finite series on a set of positive measure ⇒ avoidable
**`half_le_one_sub_norm`.** `x ∈ Q`, `y ∈ Q*`: there is `z ∈ Q` (compact) with `|y-z| ≤ ℓ/4`; `1-|y| ≥ √dℓ - ℓ/4 ≥ ℓ/2`, `1-|y| ≤ 5√dℓ + ℓ/4 ≤ 7√dℓ`. (Proved.)

**`exists_density_of_capacity_lt`.** `cap E < t`: a measure `μ` with `U^μ ≥ 1` on `E`, `μ(ℝᵈ) < t`, and `ε` with `(1+ε)μ(ℝᵈ) < t`; replace `μ` by `(1+ε)μ`: `U^μ > 1` on `E` (`U^μ ≥ 1` may be `∞`), mass `< t`.
*Localization.* `Q' = {dist(·,Q) ≤ s/8}`. `μ₁ = μ|_{Q'} + C₁ μ(ℝᵈ \ Q') · m`, `m` = normalized Lebesgue measure on `Q`. For `x ∈ Q`, `y ∉ Q'`: `|x-y| ≥ s/8`, so `|x-y|^(2-d) ≤ (s/8)^(2-d)`; and `U^m(x) ≥ (√d s)^(2-d)`. With `C₁ = (8√d)^(d-2)`, `U^{μ₁} ≥ U^μ > 1` on `E ⊆ Q`. Mass `≤ C₁ t` (`C₁ ≥ 1`).
*Smoothing.* `{U^{μ₁} > 1}` is open (lsc) and contains the compact `E`, so it contains `{dist(·,E) ≤ η}` for some `0 < η ≤ s/8`. `β` a normed `ContDiffBump` with support in `B̄(0,η)`, `β` even; `g(y) = ∫β(y-z)dμ₁(z)`. `g ≥ 0`; smooth: convolution of the constant `1` with `β` for the measure `μ₁` (finite) — `HasCompactSupport.contDiff_convolution_right`, which has no invariance hypothesis on the measure (check), or
`contDiff_of_differentiable_iteratedFDeriv`-free alternative: differentiate under the integral. `tsupport g ⊆ {dist(·,Q) ≤ s/8 + s/8}`; `∫g = μ₁(ℝᵈ)` (Tonelli). `U^{g}(x) = ∫β(z)U^{μ₁}(x-z)dz ≥ 1` for `x ∈ E` (Tonelli, translation; `U^{μ₁}(x-z) > 1` for `|z| ≤ η`). `C = C₁` (or `C₁+1`).

**`exists_poissonIntegral_le`.** `P(x,τ) = (1-|x|²)/(dσ_d|x-τ|^d) ≤ 2·5√dℓₖ/(dσ_d ρₖ(τ)^d)`, as `|x-τ| ≥ ρₖ(τ)`. Bochner integral of a bounded nonnegative function to `lintegral`.

**`measurable_wienerSeries`.** `infDist` is continuous; countable sum.

**`avoidable_of_wienerSeries_lt_top`.** `{W < ∞} = ⋃ₙ{W ≤ n}`: there is `M` such that `T = {W ≤ M}` has `σ(T) > 0`. `h = ballPoissonIntegral 1_T`: harmonic in `𝔹`, `0 ≤ h ≤ 1`, `h(0) = σ(T)/σ(S) =: h₀ > 0`; `∫h(rθ)dσ = σ(S)h₀` for `r < 1` (mean value property).
(`harmonicOnNhd_ballPoissonIntegral` holds for every integrand; mean value property: `HarmonicOnNhd.integral_toSphere_eq`.)
For each `k` let `tₖ = cap(A∩Qₖ) + 2^(-k)` (finite), `gₖ` the density for `E = A∩Qₖ` and `tₖ`, support in `Q*ₖ ⊆ 𝔹`. For `x ∈ Qₖ`, `y ∈ Q*ₖ`: `|x-y| ≤ (√d+1)ℓₖ`, and `1-|x|, 1-|y| ≥ ℓₖ/2`: `exists_mul_newtonianKernel_le` with `κ = 2(√d+1)`: `G(x,y) ≥ c|x-y|^(2-d)`. So `pₖ = c⁻¹∫G(·,y)gₖ(y)dy` is `≥ 1` on `A∩Qₖ`; by `greenPotential_properties` it is
continuous on the closed ball, `0` on the sphere, `≥ 0` and superharmonic.
`Hₖ = sup_{Qₖ}h`: `Hₖ ≤ C∫_T ℓₖρₖ^(-d)dσ`, `Hₖ ≤ 1`. *Values at 0.* If `Q*ₖ` does not meet `B(0,1/2)`: `G(0,y) ≤ C(1-|y|) ≤ Cℓₖ` on it (`exists_quotientKernel_le` at `x = 0`), so `pₖ(0) ≤ Cℓₖtₖ`. The other cubes have `ℓₖ ≥ c(d)`: finitely many, set `F₀`. So
`∑_{k∉F₀}Hₖpₖ(0) ≤ C∑Hₖℓₖcap(A∩Qₖ) + C∑2^(-k) ≤ C∫_T∑ₖℓₖ²ρₖ^(-d)cap(A∩Qₖ)dσ + 2C ≤ C(Mσ(S) + 2) < ∞`.
*The sum `s = ∑Hₖpₖ` is continuous and superharmonic.* For `r < 1` all but finitely many `Q*ₖ` lie in `|y| ≥ (1+r)/2`, and there `G(x,y) ≤ C_r(1-|y|) ≤ C'_rG(0,y)` for `|x| ≤ r` (`exists_quotientKernel_le`; `exists_mul_one_sub_le_ballGreenKernel_zero`), so `pₖ(x) ≤ C'_r pₖ(0)`: the series converges uniformly on `|x| ≤ r`. So `s` is superharmonic by `superharmonicOn_tsum` (on a closed ball in `𝔹` the finitely many other terms are bounded by their maxima).
*Conclusion.* `v = 1 - h + s` is superharmonic on `𝔹`, `v ≥ 0` (`h ≤ 1`), and on `A∩Qₖ`: `s ≥ Hₖpₖ ≥ h`, so `v ≥ 1` on `A`. A point with `v < 1`: choose a finite `F` with `∑_{k∉F}Hₖpₖ(0) ≤ h₀/4`, `s = s₁ + s₂`. `s₁` is continuous on the closed ball and `0` on the sphere: `s₁ ≤ h₀/4` on `|x| = r` for `r` near `1`. `∫s₂(rθ)dσ ≤ σ(S)h₀/4` (`SuperharmonicOn.integral_sphere_le_of_closedBall` at `x = 0`; `s₂` is superharmonic).
So `∫(s - h)(rθ)dσ ≤ σ(S)(h₀/4 + h₀/4 - h₀) < 0`: some `x`, `|x| = r`, has `s(x) < h(x)`, `v(x) < 1`. Apply `SuperharmonicOn.avoidable`.

## Part 2 (`LimitMeasure.lean`; from the bounds of the surface measure on: `BoundaryDensity.lean`)
**`exists_isLimitMeasure`.** `λₙ = (1-|y|)fₙ(y)dy` on `𝔹`. By `exists_mul_one_sub_le_ballGreenKernel_zero` `cλₙ(ℝᵈ) ≤ ∫G(0,y)fₙ → v(0)`: masses bounded by some `M` (all `n`, after finitely many finite masses). The measures of mass `≤ M` on the compact space `closedBall 0 1` form a compact set in the weak topology (Mathlib `isCompact_setOfPred_finiteMeasure_le_of_compactSpace`); let `𝒰` be an ultrafilter finer than `atTop`: `λₙ → Λ` along `𝒰`. Push `Λ` to `ℝᵈ`.
*(integral_le)* `ψ` as in the statement: `y ↦ ψ(y)K(x,y)` is continuous on the closed ball (it is `0` near `x`; `continuousOn_quotientKernel`). `∫ψK(x,·)dΛ = lim∫ψ(y)G(x,y)fₙ(y)dy ≤ lim∫G(x,y)fₙ(y)dy = v(x)` (`K(1-|y|) = G` in `𝔹`).
*(capacity_le)* `(x,y) ↦ (1-χ(y))K(x,y)` is continuous on the compact set `Q × closedBall`: zero for `y` near `Q`, and `x ≠ y` otherwise. So `x ↦ (1-χ)K(x,·)` is a continuous map from `Q` to `C(closedBall)`, with compact image, and `∫(1-χ)K(x,·)dλₙ → ∫(1-χ)K(x,·)dΛ` uniformly on `Q` (bounded masses: finite `ε`-net). Let `0 < η < δ/3`. For `𝒰`-many `n`, for all `x ∈ E`:
`1 ≤ v(x) ≤ Gfₙ(x) + η ≤ ∫Gχfₙ + 1 - δ + 2η` (`Q` lies in some `closedBall 0 r`, `r < 1`). So `∫N0(x-y)χfₙdy ≥ δ - 2η ≥ δ/2` for `η ≤ δ/4`: with `mul_capacity_le`, `cap E ≤ (2c_d/δ)∫χfₙ = (2c_d/δ)∫χ(y)/(1-|y|)dλₙ → (2c_d/δ)∫χ/(1-|y|)dΛ` (`χ/(1-|y|)` is continuous on the closed ball: its support is a compact subset of `𝔹`).

**`measure_singleton`.** For `x' ∈ 𝔹`, `x' ≠ x`, near `x`; `ψ` a bump, `1` at `x`, `0` near `x'`: `K(x',x)Λ{x} ≤ v(x') ≤ 1`. `K(x',x) ≥ G(x',x) → ∞` as `x' → x` (`exists_mul_newtonianKernel_le`). So `Λ{x} = 0`.

**`exists_surfaceMeasure_closedBall_bounds`.** Upper and lower bounds of caps. AnalysisToolkit, `AnalysisToolkit.Sphere.Euclidean.Surface`: `exists_sphereMeasure_ball_bounds` (open balls, `0 < δ ≤ 2`), `exists_sphereMeasure_ball_le`; there the dimension is one less (`d = n+1`), and `AnalysisToolkit.sphereMeasure n` is `volume.toSphere` (not `PD.sphereMeasure`: do not open both namespaces). `ball ⊆ closedBall τ r ⊆ ball τ 2r`. Or directly: the cone over the cap `S∩B̄(τ,r)` with radii in `(1-r, 1)`, `r ≤ 1`, lies in `B(τ,2r)`, and `volume(cone) = σ(cap)(1-(1-r)^d)/d ≥ σ(cap)r/d` : `σ(cap) ≤ d2^dσ_d r^(d-1)`. Lower: `B((1-r/4)τ, r/4) ⊆` cone over the cap with radii in `(1-r/2,1)`: for `z` in that ball `|z/|z| - τ| ≤ |z-τ| + (1-|z|) ≤ r/2+r/2`;
so `σ_d(r/4)^d ≤ σ(cap)·(1-(1-r/2)^d)/d ≤ σ(cap) r/2`. For `1 ≤ r ≤ 2` compare with `r = 1` and with `σ(S)`.

**`tendsto_lintegral_kernel`.** `ε > 0`; `r₀` with `m(B̄(τ,r)) ≤ εr^(d-1)` for `r ≤ r₀` (`m.real`, `m` finite). Split `ℝᵈ`: `|y-τ| > r₀`: integrand `≤ s r₀^(-d)`, total `≤ s r₀^(-d)m(ℝᵈ) → 0`. `B̄(τ,s)`: integrand `≤ s^(1-d)`, total `≤ ε`. Shells `2^js < |y-τ| ≤ 2^(j+1)s ≤ 2r₀`... with the last shells cut at `r₀`: integrand `≤ s(2^js)^(-d)`, mass `≤ ε(2^(j+1)s)^(d-1)`: total `≤ ε2^(d-1)2^(-j)`; the sum over `j` is `≤ 2^dε`.

**`exists_density`.** Let `σ' = surfaceMeasure`, `Λ = θ'σ' + Λ_s` the Lebesgue decomposition (`Measure.haveLebesgueDecomposition_add`), `θ' < ∞` a.e.; `θ(τ) = (θ'(τ)).toNNReal`. Then `∫_Tθdσ ≤ Λ(T)`. *Differentiation.* `Besicovitch.ae_tendsto_rnDeriv` for a measure `m` with respect to `σ'`: for `σ'`-a.e. `τ`, `m(B̄(τ,r))/σ'(B̄(τ,r)) → dm/dσ'(τ)`. Apply it (i) to `Λ_s`: limit `0`;
(ii) for every rational `q ≥ 0` to `m_q = |θ'-q|σ'` (locally finite: `θ' ∈ L¹(σ')`): limit `|θ'(τ)-q|`. For `τ` outside the null set and `q` with `|θ'(τ)-q| < ε`: `limsup |θ'-θ'(τ)|σ'(B̄(τ,r))/σ'(B̄) ≤ 2ε`; so the measure `m_τ = Λ_s + |θ'-θ(τ)|σ'` has `m_τ(B̄(τ,r))/r^(d-1) → 0` (upper bound of `σ'(B̄)`).
(Shorter: `VitaliFamily.ae_tendsto_average_norm_sub` for `Besicovitch.vitaliFamily σ'`, composed with `Besicovitch.tendsto_filterAt`, for `τ ↦ (θ' τ).toReal`, which is integrable.)
*The bound.* `x ∈ 𝔹`, `s = 1-|x| < η`, `|x-τ| ≤ αs`, `ψ` as in the statement. For `y` with `ψ(y) ≠ 0`, `|x-y| ≥ βs`, and `|y-τ| + s ≤ |x-y| + (α+1)s ≤ (1 + (α+1)/β)|x-y|`, so `ψ(y)K(x,y) ≤ C s|x-y|^(-d) ≤ C's/(|y-τ|+s)^d` with `C' = C'(d,α,β)` (α may be taken `≥ 0`: otherwise there is no `x`). Then
`∫ψKdΛ ≤ ∫ψK dΛ_s + ∫ψK|θ'-θ(τ)|dσ' + θ(τ)∫_SP(x,·)dσ ≤ C'∫s/(|y-τ|+s)^d dm_τ + θ(τ)`, and the first term tends to `0` as `s → 0`. All integrands are bounded (`≤ C'`-bound above), so they are integrable.

**`measure_density_lt_one_ne_zero`.** Otherwise `θ ≥ 1` a.e., and for measurable `T`: `σ(T) ≤ ∫_Tθ ≤ Λ(T)`, i.e. `surfaceMeasure d ≤ Λ` (`Measure.le_iff`; `θ` need not be measurable). With `v(x) < 1`: `ψ` continuous, `0` near `x`, `1` on the sphere: `v(x) ≥ ∫ψK(x,·)dΛ ≥ ∫_SP(x,·)dσ = 1` (`K ≥ 0`). Contradiction.

## Part 3 (`LemmaOne.lean`)
**Cut-off.** `χ = cubeCutoff`: continuous, `0 ≤ χ ≤ 1`, `1` where `dist ≤ ℓ/8` (a neighbourhood of `Q`), `tsupport ⊆ {dist ≤ ℓ/4} ⊆ 𝔹`; `1-χ(y) ≠ 0 ⇒ dist(y,Q) > ℓ/8`.

**`exists_lintegral_infDist_pow_le`.** Write `ρ = ρₖ`. Claim: `σ{τ : ρ(τ) ≤ t} ≤ Ct^(d-1)` for all `t > 0`: if `τ, τ'` are in the set then `|τ-τ'| ≤ 2t + √dℓₖ ≤ 3t` (`√dℓₖ ≤ ρ ≤ t`), so the set is in `B̄(τ',3t)`; use `exists_surfaceMeasure_closedBall_bounds` for `3t ≤ 2` and `σ(S) ≤ C ≤ C'(3t)^(d-1)` for `3t > 2`. Dyadic decomposition: on `2^js ≤ ρ < 2^(j+1)s`: `≤ (2^js)^(-d)C(2^(j+1)s)^(d-1) = C2^(d-1)2^(-j)/s`. Sum over `j ≥ 0`.

**`tsum_far_cubes_lt_top`.** Let `D(y) = dist(y,T)`, `Off = ⋃` of the far cubes. For `y ∈ Qₖ` far: `1-|y| ≤ 5√dℓₖ ≤ ¼dist(T,Qₖ) ≤ D(y)/4`; also `D(y) ≤ D(aₖ) + √dℓₖ ≤ 2D(aₖ)` (`D(aₖ) ≥ 20√dℓₖ`). So `ℓₖ^d/D(aₖ) = ∫_{Qₖ}dy/D(aₖ) ≤ 2∫_{Qₖ}dy/D(y)`, and the sum is `≤ 2∫_{Off}dy/D(y)`. In polar coordinates `y = tξ`, `s = 1-t`: `D(ξ) ≥ D(y) - s ≥ 3s` and `D(y) ≥ D(ξ) - s ≥ ⅔D(ξ)`. So
`∫_{Off}dy/D ≤ ∫_{S, D(ξ)>0}∫_0^{D(ξ)/3}(3/2)D(ξ)^(-1)ds dσ(ξ) ≤ σ(S)/2 < ∞` (`t^(d-1) ≤ 1`; `D(ξ) = 0` gives an empty range `s ≤ 0`, a null set). Polar coordinates: `MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd`, `lintegral` version.

**`Avoidable.wienerSeries_lt_top`.** `v` from `Avoidable.exists_superharmonicOn`; `fₙ` from `exists_tendsto_greenPotential`; `Λ`; `θ`. `θ < 1` on a set of positive measure. `far_k = sup_{Qₖ}∫(1-χₖ)K(x,·)dΛ`. For `j, m ∈ ℕ` let `T(j,m)` be the set of the `τ` such that for all `k` with `ℓₖ < 1/(m+1)` and `ρₖ(τ) ≤ 20√dℓₖ`: `∫(1-χₖ)K(x,·)dΛ ≤ 1 - 1/(j+1)` for all `x ∈ Qₖ`.
It is measurable (countable intersection over `k` of the whole sphere or of the open set `{ρₖ > 20√dℓₖ}`).
*A.e. point of `{θ < 1}` is in some `T(j,m)`*: apply `exists_density` at `τ` with `ε = (1-θ(τ))/2`, `β = 1/(40√d)`, `α = 20`+`1`: for `x ∈ Qₖ`, `ρₖ(τ) ≤ 20√dℓₖ`: `|x-τ| ≤ ρₖ + √dℓₖ ≤ 21√dℓₖ ≤ 21(1-|x|)`; if `1-χₖ(y) ≠ 0` then `|x-y| > ℓₖ/8 ≥ (1-|x|)/(40√d)`; `1-|x| ≤ 5√dℓₖ < η` if `m` is large. The bound is `θ + ε = 1 - ε ≤ 1 - 1/(j+1)`.
So some `T(j,m)` has `σ > 0`; let `T ⊆ T(j,m)` be compact with `σ(T) > 0` (inner regularity on the sphere). `δ = 1/(j+1)`. Show `∫_TW dσ < ∞` after removing finitely many cubes:
 1. `F = {k : ℓₖ ≥ 1/(m+1)}` is finite, and every term is bounded on the sphere (`ρₖ ≥ √dℓₖ`, capacity finite).
 2. *Near cubes*: `k ∉ F` and `ρₖ(τ) < 20√dℓₖ` for some `τ ∈ T`. `IsLimitMeasure.capacity_le` with `Q = Qₖ`, `E = A∩Qₖ`, `χₖ`, `δ`: `cap(A∩Qₖ) ≤ (C/δ)∫χₖ/(1-|y|)dΛ ≤ (C/(δℓₖ))Λ(Q*ₖ)`. With `exists_lintegral_infDist_pow_le`, `s = √dℓₖ`: `∫_Tℓₖ²ρₖ^(-d)cap ≤ Cℓₖ cap(A∩Qₖ) ≤ (C/δ)Λ(Q*ₖ)`. The sets `Q*ₖ` have bounded overlap (`exists_encard_neighbours_le`: for `z ∈ Q*ⱼ∩Q*ₖ` there are `x ∈ Qⱼ`, `y ∈ Qₖ` with `|x-y| ≤ (ℓⱼ+ℓₖ)/4` and `1-|x|`, `1-|y|` comparable, both comparable with `1-|z|`),
    so `∑Λ(Q*ₖ) ≤ NΛ(ℝᵈ) < ∞`.
 3. *Far cubes*: the others. `cap(A∩Qₖ) ≤ cap(Qₖ) ≤ (√dℓₖ)^(d-2)`; `dist(T,Qₖ) =: s ≥ 20√dℓₖ`; `∫_Tρₖ^(-d) ≤ C/s`, and `dist(aₖ,T) ≤ 2s`... (`≤ s + √dℓₖ`). So the term is `≤ Cℓₖ^d/dist(aₖ,T)`, summable by `tsum_far_cubes_lt_top`.
Hence `W < ∞` a.e. on `T`, which has positive measure.

*Remark.* `∑ₖℓₖGνₖ(y) ≤ C(1-|y|)` is false (logarithm: `A = {|y| ≤ 1-ε}` has `∫W ~ log(1/ε)`), so some differentiation theorem or maximal function is needed.

## Implementation notes
* Part 2 (`LimitMeasure.lean`, `BoundaryDensity.lean`): the points up to the one on Parts 1 and 3.
* `capacity_le`: uniformity on `Q` follows from joint continuity of `(1-χ(y))K(x,y)` on `Q × closedBall`, with a finite net taken in `Q` instead of the compactness of the image in `C(closedBall)`.
  The steps are private lemmas: `continuousOn_cut_mul_kernel_prod`, `eventually_forall_integral_mul_le` (finite net), `capacity_le_of_le_greenPotential` (one density), `continuousOn_div_one_sub_norm`.
* `measure_singleton`: the bump is the tent `max 0 (1 - 2|y-x|/|x'-x|)`.
* The hypothesis `χ ≤ 1` of the field `IsLimitMeasure.capacity_le` is not used in its proof.
* Extra import: `TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution` (`locallyIntegrable_newtonianKernel`).
* Public lemmas not listed above: `continuousOn_cut_mul_kernel`, `mul_quotientKernel_nonneg`, `integrable_of_continuousOn_ball` (used in both files).
* The bounds for the surface measure of small balls are those of AnalysisToolkit.
* SIMPLIFICATION: in `tendsto_lintegral_kernel` the dyadic shells are not cut at a radius `r₀` depending on `ε`. The kernel is bounded by a whole dyadic series (`lintegral_kernel_le_tsum`), and dominated convergence for series replaces the estimate with `ε`.
* In `exists_density` the Lebesgue points come from `VitaliFamily.ae_tendsto_average_norm_sub`, not from rational approximation. The kernel lemma is applied separately to the singular part and to `|θ' - θ(τ)| σ'`; the estimate of the absolutely continuous part is `lintegral_withDensity_le_add`.
* The bound in `exists_density` is proved with lower Lebesgue integrals, so that no measurability of the quotient kernel is needed there.
* Parts 1 and 3 (`LemmaOneIf.lean`, `LemmaOne.lean`):
  - `exists_density_of_capacity_lt`: evenness of the bump is not used (only its support); the potential of the mollification is computed by translation and Tonelli.
  - SIMPLIFICATION (`Avoidable.wienerSeries_lt_top`): neither the measurability of `T(j,m)` nor a compact subset of it is needed. `σ` is applied to `T = T(j,m)` as an outer measure; `W < ∞` a.e. for `σ.restrict T`, and `σ T ≠ 0` gives the claim.
  - In the values at `0` of Part 1, the exceptional set `F₀` is given by "`Q*ₖ` meets `|y| ≤ 1/2`".
  - The integrability of `G(x,·)g` (Part 1) comes from `|G(x,y)| ≤ |N(x-y)| + C` (Tau Ceti `exists_abs_ballGreenKernel_le`) and the
    local integrability of the Newtonian kernel, not from the potential of `g`.
  - `tsum_far_cubes_lt_top`: all that is used on a ray is `4(1-|y|) ≤ D(y)` on `Off`
    (private `lintegral_ray_indicator_inv_infDist_le`).
  - Public names added by the quality pass: `exists_mem_cube_dist_le_of_mem_fatCube`, `IsWhitney.fatCube_subset_ball`,
    `measurable_infDist_sphere` (`LemmaOneIf.lean`); `continuous_cubeCutoff`, `cubeCutoff_nonneg`, `cubeCutoff_le_one`,
    `cubeCutoff_eq_one`, `mem_fatCube_of_cubeCutoff_ne_zero` (`LemmaOne.lean`).
