# M01 — Superharmonic functions and avoidable sets
Files `Superharmonic.lean` (copied from MR2297888, complete) , `SuperharmonicTools.lean` and `Bridge.lean`.

"Superharmonic" in this project means *continuous* and with the local super-mean-value property. The harmonic measure is the infimum of the upper functions `v ≥ 0`, superharmonic on `D \ A`, with lower limits `≥ 1` at the points of `A`.
For relatively closed `A` this is the usual harmonic measure (MR2297888 discusses it, and proves the relation with exhaustions).

## `Avoidable.exists_superharmonicOn`
Let `x₀ ∈ 𝔹 \ A` with harmonic measure `< 1`. `exists_isSupersolution_lt` gives an upper function `u` with `u x₀ < 1`. By `IsSupersolution.min_one` also `w = min(u, 1)` is one.
Define `v = 1` on `A` and `v = w` off `A` (`Set.piecewise` or `if`). Then `0 ≤ v ≤ 1` on `𝔹`, `v = 1` on `A`, `v x₀ < 1`.
* Continuity on `𝔹`. `𝔹 \ A` is open, and there `v = w` locally, continuous. At `ξ ∈ A`: `v ξ = 1`, `v ≤ 1` everywhere on `𝔹`, and for `δ > 0` the boundary condition gives `1 - δ ≤ w x` for `x ∈ 𝔹 \ A` near `ξ`; for `x ∈ A` it is trivial. So `v → 1` within `𝔹`.
* Super-mean value. At `x ∈ 𝔹 \ A`: small balls lie in the open set `𝔹 \ A`, where `v = w`. At `ξ ∈ A`: small balls lie in `𝔹`, `v ≤ 1` there, so the average is `≤ 1 = v ξ` (`v` is integrable on small balls: continuous on a closed ball in `𝔹`).
`exists_lift` of the vendored file does something similar and may be used as a model.

## `SuperharmonicOn.avoidable`
`v` restricted to `𝔹 \ A` is an upper function: superharmonic (`mono`), `≥ 0`, and at `ξ ∈ A` continuity gives `v x ≥ v ξ - δ ≥ 1 - δ` near `ξ`. If `v x₀ < 1` with `x₀ ∈ 𝔹`, then `x₀ ∉ A` because `v ≥ 1` on `A`; `harmonicMeasure_le` gives `ω(x₀) ≤ v x₀ < 1`.

## `SuperharmonicTools.lean`
The definition asks for the super-mean-value property on small balls only, and the radii may depend on the function; so it does not pass directly to infinite sums. The statements of this file repair this.
* `integral_sphere_le_of_closedBall` (proved): compare `v` on `ball x s` with the harmonic function with the same boundary values.
* `setAverage_ball_le`: integrate the last inequality for the radii `r ∈ (0, s)` (`closedBall x r ⊆ U`) with `r^(d-1)dr`: polar coordinates `setIntegral_ball_zero_eq_integral_Ioo` (Tau Ceti, `HaarToSphere`) after the translation by `x`; the constant function gives the volume of the ball. (The comparison on the ball itself goes in the wrong direction.)
* `superharmonicOn_tsum`, `comp_smul` (proved).

## Implementation notes
* `Avoidable.exists_superharmonicOn`: `v` is defined with `if x ∈ A`.
* `SuperharmonicTools.lean` has two public statements not listed above:
  `SuperharmonicOn.exists_harmonicOnNhd_ball_le` (the comparison with the harmonic function with the
  same values on a sphere; also used in `GreenApprox.lean`) and `SuperharmonicOn.setIntegral_ball_le`
  (`∫_{B(x,s)} v ≤ |B(x,s)| v(x)`, from which `setAverage_ball_le` follows).
* `Bridge.lean`: the two directions are proved for a general open set `D` (`exists_superharmonicOn_of_harmonicMeasure_lt`, `SuperharmonicOn.harmonicMeasure_lt_one`); the ball and Section 5 (`D = ℝᵈ`) are special cases.
