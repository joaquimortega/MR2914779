# M03 — Whitney cubes
File `Whitney.lean`. Closed cubes `cube a ℓ = ∏ [aᵢ, aᵢ + ℓ]`, indexed by `ℕ`.

## Cubes
`cube a ℓ` is the preimage of `Icc a (a+ℓ)` (product order on `Fin d → ℝ`) under the homeomorphism `EuclideanSpace ≃ (Fin d → ℝ)` (`(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm`, `PiLp.continuousLinearEquiv`), which preserves the volume (`EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, `PiLp.volume_preserving_ofLp`).
Compact: `isCompact_Icc`. Volume: `Real.volume_Icc_pi`. The interior contains the preimage of the product of the open intervals, which has the same volume (`Real.volume_pi_Ioo`); hence the difference is null.
`dist x y = √(∑ (xᵢ-yᵢ)²) ≤ √(d ℓ²)`: for `ℓ < 0` and `d ≥ 1` the cube is empty; for `d = 0` both sides are `0`. `closedBall_cubeCenter_subset`: `|xᵢ - cᵢ| ≤ |x - c| ≤ ℓ/2`.

## Consequences of the definition
* `subset_ball`: from `iUnion_eq`. `one_sub_norm_le`: with `z` from `le_diam`, `1 - |x| ≤ 1 - |z| + |x - z| ≤ 4√dℓ + √dℓ`.
* `le_infDist`: for `x ∈ Q`: `|τ - x| ≥ 1 - |x| ≥ √dℓ`; the cube is nonempty (`le_csInf`, `Metric.le_infDist`).
* `dist_le_two_mul_infDist`: for `x, y ∈ Q`, `|x-τ| ≤ |x-y| + |y-τ| ≤ √dℓ + |y-τ|`; infimum over `y`: `≤ √dℓ + ρ ≤ 2ρ`.
* `lintegral_ball_eq_tsum`: the interiors are disjoint and the boundaries are `volume`-null, so the cubes are `μ`-almost disjoint (`μ ≪ volume`): `lintegral_iUnion₀` with `AEDisjoint`.
* `exists_encard_neighbours_le`. We may take `R ≥ 0` (monotone). Let `j` be in the set, with `x ∈ Qⱼ`, `y ∈ Qₖ`. `1-|x| ≤ (1-|y|) + |x-y| ≤ (1+R)(1-|y|)` and in the same way `1-|y| ≤ (1+R)(1-|x|)`. With `√dℓ ≤ 1-|·| ≤ 5√dℓ` on a cube:
  `ℓⱼ ≤ 5(1+R)ℓₖ` and `ℓₖ ≤ 5(1+R)ℓⱼ`. Also `|x-y| ≤ 5R√dℓₖ`. So `Qⱼ` lies in the ball with centre `aₖ` and radius `C' ℓₖ`, `C' = √d(1 + 5R + 5(1+R))`. The `Qⱼ` have disjoint interiors of volume `ℓⱼ^d ≥ (ℓₖ/(5(1+R)))^d`,
  so every finite subset of the set has cardinal at most `N = ⌈σ_d (5(1+R)C')^d⌉`; hence `encard ≤ N` (a set all of whose finite subsets have at most `N` elements).
* `finite_le_side`: the same volume count in `𝔹`: `n η^d ≤ σ_d`.
* `weight_comparable`: on `Q`, `1-|x| ≤ 1-|x|² ≤ 2(1-|x|)`, so `√dℓ ≤ 1-|x|² ≤ 10√dℓ`; `ρ ≤ |x-τ| ≤ 2ρ`. So the first quotient is `≤ 2^d/d` times the second one and the second `≤ 100 d` times the first. All denominators are positive (`ρ ≥ √dℓ > 0`).

## `exists_isWhitney`
Dyadic half-open cubes `D(n, m) = ∏ [mᵢ2^(-n), (mᵢ+1)2^(-n))`, `n ∈ ℕ`, `m ∈ ℤᵈ` (Tau Ceti `dyadicCube` on `ι → ℝ`, or directly with floors). Call `(n, m)` *good* if the closed cube `D̄` lies in `𝔹` and `√d 2^(-n) ≤ 1 - |x|` for all `x ∈ D̄`. Take the good cubes whose ancestors `(n', m')`, `n' < n`, are all not good
(`m'ᵢ = ⌊mᵢ 2^(n'-n)⌋`).
* *Cover.* `x ∈ 𝔹`: for `n` with `2√d2^(-n) ≤ 1-|x|` the cube of generation `n` that contains `x` is good (points of it have `1-|y| ≥ 1-|x|-√d2^(-n)`). Take the least good `n`.
* *Disjoint.* Two different half-open dyadic cubes are disjoint or one is an ancestor of the other; the second case is excluded. The interior of the closed cube is in the half-open cube.
* `diam ≤ dist`: definition of good. *`dist ≤ 4 diam`*: if `n ≥ 1`, the father is not good: there is `z` in its closed cube with `1-|z| < 2√dℓ` (also when the father is not contained in `𝔹`: then a point has `1-|z| ≤ 0`). Any `x ∈ Q` has `|x-z| ≤ 2√dℓ`, so `1-|x| ≤ 4√dℓ`.
  If `n = 0`: `ℓ = 1`, and `1-|x| ≤ 1 ≤ 4√d`.
* *Index by `ℕ`*: the set of selected pairs is countable; it is infinite because finitely many compact cubes in `𝔹` do not cover `𝔹` (a finite union is compact, `𝔹` is not closed for `d ≥ 1`). `Denumerable` equivalence. The disjointness for `j ≠ k` needs injectivity of `(n,m) ↦ (a,ℓ)`: not needed, distinct indices are distinct pairs.
* *Library.* Tau Ceti has maximal dyadic cubes: `exists_subset_pairwiseDisjoint_forall_dyadicCube_subset`, `dyadicCube_subset_or_disjoint`, `closure_dyadicCube` (cube of level `k` has side `2^k`: `k = -n`). Take `T` = good cubes of level `≤ 0`. The father of a selected cube of level `< 0` is not in `T`: otherwise it lies in a selected cube, which meets the first one, so they are equal, against the volumes.
  The file `DyadicCube` is compiled; `DyadicCube/Euclidean` is not: do not import it.

## Implementation notes
* A *good* cube is a dyadic cube of level `≤ 0` with `√d 2^k ≤ 1 - |x|` on its closure; that it lies in `𝔹` follows and is not part
  of the definition. The closure is written as `cube (dyadicCorner k m) (2^k)`, without `closure_dyadicCube`.
* The boundary of a cube is null because it is the frontier of a convex set (`convex_cube`, public).
