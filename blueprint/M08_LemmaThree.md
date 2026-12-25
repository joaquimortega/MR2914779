# M08 — Lemma 3 and Proposition 1
Files `CubeEstimate.lean` (one cube, no unit ball), `Admissible.lean` (conditions (5)–(7)), `PropositionOne.lean`. Paper pp. 1993–1995. Write `m = d-2`.

## Upper bound, `lintegral_capacity_le`
As in the paper: the capacity is at most the sum of the capacities of the balls that meet `Q`. A.s. (regular realisation) `cap(A_𝒫∩Q) ≤ ∫_{Q̂}φ^m dN` (`capacity_archipelago_inter_le`), and `𝔼∫_{Q̂}φ^m dN = ∫_{Q̂}φ^m dΛ` (`lintegral_lintegral` with the indicator of `Q̂`). `lintegral_mono_ae` needs no measurability of the left side.

## Lower bound, deterministic part: `exists_mul_card_le_capacity`
Subcubes of side `s/n`, `Q''ⱼ` concentric with side `s/(4n)`: lowest corner `b + (s/n)(j + 3/8)`. Take `κ = min(1, 4^(-m), σ_d(4√d)^(-d), (σ_d2^d d)^(-m/2))`; `n^dρ^m ≤ κs^m`. Put `ρ' = ρ/s`. (i) `ρ'^m ≤ κn^(-d) ≤ κn^(-m)`, so `ρ' ≤ κ^(1/m)/n ≤ 1/(4n)` if `κ ≤ 4^(-m)`. (ii) `R' := σ_d^(-1/d)ρ'^(1-2/d) = σ_d^(-1/d)(ρ'^m)^(1/d) ≤ σ_d^(-1/d)κ^(1/d)/n ≤ 1/(4√d n)` if `κ` is small.
(iii) `ρ' ≤ 1/√(σ_d2^d)·(1/√d)` if `κ` is small.
For `j ∈ J` choose an atom `pⱼ ∈ Q''ⱼ`. The distance from `Q''ⱼ` to the complement of the subcube is `3s/(8n) > ρ`, so `B(pⱼ,ρ) ⊆ Q`, and `B(pⱼ,ρ) ⊆ B̄(pⱼ,φ(pⱼ)) ⊆ A` (`pⱼ ∈ Q ⊆ D`). For `i ≠ j` some coordinate differs by `≥ s/n - s/(4n) = 3s/(4n)`: `|pᵢ-pⱼ| ≥ 3s/(4n)`.
Scale by `α = 1/(√d s)`: `y_j = αpⱼ`, radii `ρ'/√d`, all balls in the ball of radius `1` around `α·centre(Q)` (`Q` has radius `√ds/2`; `½ + ` nothing: the balls are inside `αQ`, contained in the closed ball of radius `1/2`). Their enlarged radii are `σ_d^(-1/d)(ρ'/√d)^(1-2/d) ≤ R' ≤ 1/(4√dn) < ½·3/(4√dn)`: disjoint. (18) and `capacity_smul`, `capacity_ball`:
`cap(A∩Q) ≥ cap(⋃B(pⱼ,ρ)) = α^(-m)cap(⋃B(yⱼ,αρ)) ≥ α^(-m)c∑(αρ)^m = cρ^m|J|`. (Index the finite set `J` by `ℕ` for (18): an injection `J → ℕ`.)

## Lower bound: `exists_mul_le_lintegral_capacity`
*Gap of the paper*: it takes `N` = integer part of a quantity that can be `< 1`, and then there are no cubes `Q''`. Repair: use smaller balls, of radius `ρ = ηφ₀`, `0 < η ≤ 1` depending on `d, B, M`; capacity is monotone.
If `ν₀ = 0`, `ν ≤ 0` on `Q` and `Λ(Q) = 0`: trivial. Let `ν₀ > 0`. `X = κ(s/ρ)^m`; since `ρ ≤ ηBs`, `X ≥ κ(ηB)^(-m) ≥ 1` for `η = min(1, κ^(1/m)/B)`. `n = ⌊X^(1/d)⌋ ≥ 1`, `n ≥ ½X^(1/d)`. So `n^dρ^m ≤ κs^m` and `n^(-d) ≤ 2^dκ^(-1)(ρ/s)^m`.
`Λ(Q''ⱼ) ≤ Cν₀(s/4n)^d ≤ C'ν₀s^d(ρ/s)^m = C'ν₀s²ρ^m ≤ C'M =: M'` (`η ≤ 1`). For `0 ≤ u ≤ M'`: `1-e^(-u) ≥ c'u`, `c' = (1-e^(-M'))/M'` (concavity) or `1/(1+M')`: `1-e^(-u) ≥ u/(1+u)`. Let `J(ω) = {j : N(Q''ⱼ) ≠ 0}`; for regular `N ω`, each such `Q''ⱼ` contains an atom (contrapositive of `apply_eq_zero`). So
`𝔼cap(A∩Q) ≥ cρ^m𝔼|J| = cρ^m∑ⱼP(N(Q''ⱼ) ≠ 0) ≥ cc'ρ^m∑ⱼΛ(Q''ⱼ) ≥ cc'ρ^mn^dν₀(s/4n)^d = cc'4^(-d)ρ^mν₀s^d ≥ cc'4^(-d)C^(-1)η^mφ₀^mΛ(Q)`.
`Λ(Q''ⱼ)`, `Λ(Q)` are `withDensity` integrals of `ofReal ν` over subsets of `D`: compare with constants times the volume. `𝔼|J|` as `lintegral` of a finite sum of indicators.

## `Admissible.lean`
Notation `δ(x) = 1-|x|`.
* `exists_radius_le`: `c' = max(c, 1/2)`; multiply by `δ(x) > 0`.
* `exists_comparable`: may assume `R > 0` (`R ≤ 0`: `x = y`, `C ≥ 1`). `δ₀ = min(δ(x),δ(y))`. On the segment `δ ≥ δ₀` (`|·|` is convex). `|x-y| ≤ Rδ₀`. `N` an integer `> 2R`; points `zᵢ = x + (i/N)(y-x)`; `|zᵢ₊₁-zᵢ| ≤ Rδ₀/N < δ₀/2 ≤ δ(zᵢ)/2`: by (5) `φ(zᵢ₊₁) ≤ C₀φ(zᵢ)`, also for `ν`; `C = C₀^N`.
* `exists_mul_le`: (7) means: `∃ C, r₀ < 1`: `δ(x)φ^mν ≤ C/δ(x)` for `r₀ < |x| < 1` (unfold `IsBigO`, `eventually_comap`, `mem_nhdsWithin`; the quantities are `≥ 0`). For `|x| ≤ r₀` compare with `0` by `exists_comparable` with `r₀ ≥ 0`, `R = r₀/(1-r₀)` (`|x| ≤ r₀ ≤ R(1-|x|)` and `r₀ ≤ R`): `φ(x) ≤ Cφ(0)`, `ν(x) ≤ Cν(0)`, `δ ≤ 1`.
* `intensity_lt_top`: `K ⊆ closedBall 0 r`, `r < 1`: `ν ≤ Cν(0)` there, finite volume.
* `exists_hatSet_subset`: `Q ⊆ closedBall 0 r` (empty `Q` trivial). `p ∈ Q̂`: `q ∈ Q` with `|p-q| ≤ φ(p) ≤ cδ(p)`; `1-r ≤ δ(q) ≤ (1+c)δ(p)`, so `|p| ≤ 1-(1-r)/(1+c) < 1`.
* `archipelago_subset`: `|x| ≤ |p| + cδ(p) < 1`.
* `isOpen_diff_archipelago`: `x ∈ 𝔹 \ A`; `V = closedBall x r ⊆ 𝔹`; the balls that meet `V` have centres in a compact `K ⊆ 𝔹`, finitely many atoms; the complement of their union is open.
* `exists_encard_hatSet_le`: `p ∈ Q̂ⱼ∩Q̂ₖ`: `x ∈ Qⱼ`, `y ∈ Qₖ` with `|p-x|, |p-y| ≤ cδ(p)`; `δ(x), δ(y) ≥ (1-c)δ(p)`; `|x-y| ≤ 2cδ(p) ≤ (2c/(1-c))min(δ(x),δ(y))`: `exists_encard_neighbours_le` with `R = 2c/(1-c)`.

## `lemma3`
`x ∈ Q = Qₖ`, `ℓ = ℓₖ`, `δ ~ ℓ` on `Q`. *Upper.* `lintegral_capacity_le` with `Λ = intensity`; for `p ∈ Q̂`, `q ∈ Q` as above: `δ(p) ≤ δ(q)/(1-c) ≤ Cℓ`, `δ(p) ≥ δ(q)/(1+c) ≥ cℓ`, `|p-x| ≤ Cℓ ≤ R min(δ(p),δ(x))`: `φ(p) ≤ Cφ(x)`, `ν(p) ≤ Cν(x)`. `Q̂ ⊆ B̄(x,Cℓ)`: `∫_{Q̂}φ^mdμ ≤ Cφ(x)^mν(x)ℓ^d ≤ C'φ(x)^mμ(Q)` (`ν ≥ ν(x)/C` on `Q`).
*Lower.* Replace `C` by `max C 1`; `φ₀ ≤ φ(p)`, `ν₀ ≤ ν(p)` for `p ∈ Q` is `exists_comparable` with `x`, `p` exchanged and `R = 1`. `exists_mul_le_lintegral_capacity` with `D = 𝔹`, `b = aₖ`, `s = ℓ`, `φ₀ = φ(x)/C`, `ν₀ = ν(x)/C`, constant `C²`; `φ₀ ≤ φ(x) ≤ δ(x) ≤ 5√dℓ`; `s²φ₀^mν₀ ≤ δ(x)²φ(x)^mν(x) ≤ M`. The constants do not depend on `k`, `x`, the decomposition or the process.
`aemeasurable_capacity`: `capFunctional ∘ N`, a.e. equal by `ae_isRegularIn`, `exists_hatSet_subset`, `capFunctional_eq_capacity`.

## `proposition1`
`𝔼W = ∑ₖ(ℓₖ²/ρₖ^d)𝔼cap(A∩Qₖ)` (`lintegral_tsum`, a.e. measurable terms). `balayage = ∑ₖ∫_{Qₖ}(1-|x|²)²|x-τ|^(-d)φ^mν dx` (`lintegral_ball_eq_tsum` with `μ = volume`). On `Qₖ`: `(1-|x|²)²|x-τ|^(-d) ~ ℓₖ²ρₖ^(-d)` (`weight_comparable`), `φ ~ φ(xₖ)`; so the `k`-th integral `~ ℓₖ²ρₖ^(-d)φ(xₖ)^mμ(Qₖ)`, with `xₖ = aₖ`. Lemma 3 term by term.

## Implementation notes (`CubeEstimate.lean`)
* `κ = min(4^(-m), σ_d(4√d)^(-d), (σ_d2^d)^(-m/2))`: the factor `1` is not needed, and the third term needs no power of `d`
  because the scaled radius is at most `ρ/s`.
* The case `ν₀ = 0` of the lower bound is not treated separately.
* NOTEBOOK: in the lower bound the paper takes for the number `N` of subdivisions the integer part of a quantity that can be
  smaller than `1`, and then there is no cube `Q''`. Here the small balls have radius `ηφ₀`, where `η ≤ 1` depends only on the
  constants of the statement.
* The property (18), after the scaling, is a private lemma for balls of one radius indexed by a finite type, inside a cube of side
  `s`, with a lower bound for the distances of the centres.
* `CubeEstimate.lean` imports `Whitney.lean`, for the elementary facts on cubes.

## Implementation notes (`Admissible.lean`)
* `exists_comparable`: no separate case `R ≤ 0`; the chain uses `max R 0` and `⌊2 max(R, 0)⌋ + 1` steps.

## Implementation notes (`PropositionOne.lean`)
* In `proposition1` the density `ν` stays inside the integral over each cube; only the weight and `φ^(d-2)` are compared with
  constants (the constant of the comparison is `weight_comparable` times that of `φ` on a cube).
