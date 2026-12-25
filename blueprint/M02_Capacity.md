# M02 — Potentials and Newtonian capacity
File `Capacity.lean`. Definition: `cap E = inf { μ(ℝᵈ) : U^μ ≥ 1 on E }` (all measures; infinite ones do not matter). This is the dual formula of the classical capacity (for Borel sets they agree). It needs no equilibrium measure, and `cap` is monotone,
countably subadditive and outer regular for free.

## Potentials
* `measurable_kernel`: `edist` is measurable (continuous), powers and `ENNReal.inv` are measurable.
* `measurable_potential`: `Measurable.lintegral_prod_right`-type lemma, s-finite `μ`.
* `lowerSemicontinuous_potential`: for fixed `y`, `x ↦ (edist x y ^ (d-2))⁻¹` is continuous with values in `[0, ∞]`, so lsc; Fatou (`lintegral_liminf_le` holds for every countably generated filter, so directly for `𝓝 x`, with `lowerSemicontinuousAt_iff_le_liminf`) (`lintegral_liminf_le`): in the first countable space it is enough to take sequences `xₙ → x`: `U(x) = ∫ lim k(xₙ, y) dμ ≤ liminf U(xₙ)`.
  The Fatou lemma of Mathlib needs only measurability of each `k(xₙ, ·)`, not of `μ`.
* `potential_add`, `potential_smul`, `potential_sum`, `potential_mono`: the same for `lintegral`.
* `lintegral_potential_comm`: Tonelli and `edist_comm`.

## The sphere
`potential_sphereMeasure` (Newton). Tau Ceti: `integral_newtonianKernel_sub_smul_sphere` gives `∫_S N0(x - Rθ) dσ(θ) = max(|x|, R)^(2-d)/(d-2)`, with `N0 = c_d |x|^(2-d)`, `c_d = 1/(d(d-2)σ_d)`; divide by `σ(S) = d σ_d` (`Measure.toSphere_apply_univ`).
The integrand is `≥ 0` and integrable (look for the integrability in the same Tau Ceti file); for `|x| = R` the kernel is infinite at one point, a null set for `σ` (`d ≥ 2`). Translate by `a`. Pass from Bochner to `lintegral` with `ofReal_integral_eq_lintegral_ofReal`.
Integrability: `integrable_toSphere_newtonianKernel_sub_smul` (file `ShellPotential`); points are null: `Measure.toSphere_singleton`. `newtonianKernel` is not exposed: use `newtonianKernel_def`; `newtonianKernel d 0 = 0`, while the kernel of `potential` is `∞` at the pole: they agree off one point. (`newtonConst` is defined later, in `Green.lean`.)
`isProbabilityMeasure_sphereMeasure`: `σ(S)` is neither `0` nor `∞`. `sphereMeasure_compl_sphere`: `|r θ| = r`.
`potential_restrict_ball_of_le_dist`, `exists_potential_restrict_ball_le`: Tau Ceti `setIntegral_ball_newtonianKernel_sub_of_le_norm_sub`, `setIntegral_ball_newtonianKernel_sub_of_norm_sub_le` (exact formulas); divide by `c_d`.
Integrability on the ball: the Tau Ceti lemma is private; for `R > 0` the explicit value is `> 0`, so `Integrable.of_integral_ne_zero` applies. In the second one the bound for all `x` follows from: outside `R^d/dist^(d-2) ≤ C R²`, inside the explicit formula `≤ C R²`; for `R ≤ 0` the ball is empty.

## Capacity
* `capacity_le`: definition. `mul_capacity_le`: if `t = 0` trivial. If `t = ∞`: for every `ε > 0` the measure `ε μ` has potential `∞` on `E`, so `cap E ≤ ε μ(ℝᵈ)`; if `μ(ℝᵈ) < ∞` then `cap E = 0` and `∞ · 0 = 0`; otherwise trivial. Else use `t⁻¹ μ`.
* `capacity_mono`, `capacity_empty` (zero measure). `capacity_iUnion_le`: countable index; `ε`-argument: `μᵢ` with mass `≤ cap Eᵢ + εᵢ`, `∑ εᵢ ≤ ε`; `Measure.sum μᵢ`; its potential is `≥ 1` on every `Eᵢ`. (Trivial if some `cap Eᵢ = ∞`.)
* `measure_le_mul_capacity`: let `μ` with `U^μ ≥ 1` on `E`; if `μ` has infinite mass and `C ≠ 0` trivial, if `C = 0` then `ν = 0` (the kernel is `> 0` everywhere, `(edist)⁻¹ ≠ 0`, so `U^ν = 0` forces `ν = 0`). For finite `μ`:
  the set `F = {U^μ ≥ 1}` is measurable and contains `E`; `ν E ≤ ν F ≤ ∫ U^μ dν = ∫ U^ν dμ ≤ C μ(ℝᵈ)`. Take the infimum (`ENNReal.mul_iInf_of_ne`-type lemma; `C ≠ ∞`).
* `capacity_closedBall`: `r = 0`: `≤`: the measure `ε δ_a` has potential `∞` at `a`, so the capacity is `0 = 0^(d-2)` (`d - 2 ≥ 1`). `r > 0`: `≤`: `r^(d-2) · sphereMeasure a r` has potential `1` on the ball (Newton). `≥`: `ν = sphereMeasure a r` has potential `≤ r^(2-d)` everywhere and
  `ν(closedBall) = 1`; `measure_le_mul_capacity` gives `1 ≤ r^(2-d) cap`.
* `capacity_smul`: for `μ` with `U^μ ≥ 1` on `E`, the image `μ'` of `μ` under `x ↦ αx` has `U^{μ'}(αx) = α^(2-d) U^μ(x)`; so `cap(αE) ≤ α^(d-2) cap E`; the converse by applying this to `α⁻¹`.
* `capacity_lt_top`: `E` in a closed ball. `capacity_ball`: `≤` monotone; `≥`: `closedBall a s ⊆ ball a r` for `s < r`, let `s → r`; `r = 0` trivial.
* `exists_isOpen_capacity_lt`: choose `μ` with `U^μ ≥ 1` on `E`, `μ(ℝᵈ) < t`, and `ε > 0` with `(1+ε) μ(ℝᵈ) < t` (`μ` finite). `U = {U^{(1+ε)μ} > 1}` is open (lsc) and contains `E`; `cap U ≤ (1+ε) μ(ℝᵈ) < t`.
* `exists_countable_isOpen_capacity`: the finite unions of a countable basis of the topology (`TopologicalSpace.countableBasis`), enumerated by `ℕ`. If `cap K < t`, take the open `U ⊇ K` above, cover the compact `K` by finitely many basis sets inside `U`.

## (18): `exists_mul_tsum_le_capacity_iUnion_ball`
This is the argument of Aikawa–Borichev in the form needed. Put `m = d - 2`, `rᵢ = σ_d^(-1/d) ρᵢ^(1-2/d)`, so that `volume(B(yᵢ, rᵢ)) = σ_d rᵢ^d = ρᵢ^(d-2)`. The condition `ρᵢ ≤ 1/√(σ_d 2^d)` says `ρᵢ² σ_d 2^d ≤ 1`, that is `(2ρᵢ)^d σ_d ≤ ρᵢ^(d-2)`, i.e. `2ρᵢ ≤ rᵢ`.
Let `E = ⋃ B(yᵢ, ρᵢ)`. Suppose first that `I` is finite. Let `ν = ∑ᵢ ρᵢ^(d-2) · sphereMeasure yᵢ (ρᵢ/2)`; it is carried by `E`, and `ν(E) = ∑ ρᵢ^(d-2)`. Claim: `U^ν ≤ C` everywhere, `C = C(d)`. Then `measure_le_mul_capacity` gives `∑ ρᵢ^(d-2) ≤ C cap E`, and `cap B(yᵢ,ρᵢ) = ρᵢ^(d-2)`. (No reduction to finite `I` is needed: `Measure.sum` over `I` is s-finite, `potential_sum` holds for every index type.)
Proof of the claim. Fix `x`. (a) If `|x - yᵢ| ≥ rᵢ` the potential of the `i`-th term at `x` is `ρᵢ^(d-2) |x-yᵢ|^(2-d) = ∫_{B(yᵢ,rᵢ)} |x-y|^(2-d) dy` (`potential_restrict_ball_of_le_dist` and the volume identity; `max(|x-yᵢ|, ρᵢ/2) = |x-yᵢ|`).
(b) The balls `B(yᵢ,rᵢ)` are disjoint, so at most one `i` has `|x-yᵢ| < rᵢ`; its term is at most `ρᵢ^(d-2) (ρᵢ/2)^(2-d) = 2^(d-2)`. (c) The balls `B(yᵢ, rᵢ)` lie in a ball of radius `R = R(d)` around `z`: `|yᵢ - z| < 1` and `rᵢ ≤ σ_d^(-1/d)` as `ρᵢ ≤ 1`
(`ρᵢ ≤ 1` because `B(yᵢ,ρᵢ) ⊆ B(z,1)`). Summing (a) over disjoint balls: `≤ ∫_{B(z,R)} |x-y|^(2-d) dy ≤ C` (`exists_potential_restrict_ball_le`). Total `≤ C + 2^(d-2)`.
The hypothesis `2ρᵢ ≤ rᵢ` is used in (a): it gives `ρᵢ/2 < rᵢ ≤ |x-yᵢ|`.

## Implementation notes
* `mul_capacity_le`: no separate case `t = ∞`; the proof reduces to finite `s < t` (`ENNReal.mul_le_of_forall_lt`) and uses
  `s⁻¹μ`. `capacity_closedBall` with `r = 0` applies it with `t = ∞` to `dirac a`.
* (18): the radius of the ball that contains the large balls is bounded with `ρᵢ ≤ 1/√(σ_d2^d)`,
  without first showing `ρᵢ ≤ 1`.
* The identity `(σ^(-1/d) ρ^(1-2/d))^d = σ⁻¹ ρ^(d-2)` is the public lemma `rpow_neg_inv_mul_rpow_one_sub_pow`
  (also used in `CubeEstimate.lean`).
