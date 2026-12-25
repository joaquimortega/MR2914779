# Referee report rv1: Lemma 1 (M01, M04, M05)

Scope: `Bridge`, `Superharmonic`, `Green`, `GreenApprox`, `LemmaOneIf`, `LimitMeasure`, `LemmaOne`, and Part A of M11 as a client of the interfaces.
Snapshot: the review is of the scaffold before commit `be13d8d` (that commit changes no statement of these files). While the report was being finished the working tree already contained changes for F2–F9 and for `hθm` (F10); see the last section.
How to read the evidence: **[Lean]** = compiled in `scratch/rv1/` (T1, T2, T3; other declarations of the project used as black boxes with their `sorry`); **[paper]** = checked by hand; **[num]** = numerics.

## Verdicts
| File | Statements | Written proof |
|---|---|---|
| `Superharmonic.lean` | ok (complete) | — |
| `Bridge.lean` / M01 | true; one unused hypothesis (F4) | correct |
| `Green.lean` / M04 | true; unused hypotheses (F7, F8); one lemma missing for M11 (F2) | correct |
| `GreenApprox.lean` / M04 | true | **one step fails as written (F1)**; the repair is short |
| `LemmaOneIf.lean` / M05.1 | true; one unused hypothesis (F5) | correct; one helper to be stated (F3) |
| `LimitMeasure.lean` / M05.2 | true; one avoidable hypothesis (F10) | correct |
| `LemmaOne.lean` / M05.3 | true; unused hypotheses (F4, F6, F9) | correct |

No blocker: no false statement was found, and the new proof of Lemma 1 is correct after F1. **Do not freeze before F1–F10 are settled**: `GUIDE_impl` tells the implementers to stop on an unused hypothesis, and the linter does report one in a theorem signature [Lean, T2].

## Major findings

**F1. `exists_mollification` (M04): `ContDiffBump` is not known to be radial.** *Major (proof step).*
The proof takes "a smooth radial bump (`ContDiffBump`, normed)". In Mathlib a `ContDiffBump` is built from `someContDiffBumpBase = Nonempty.some _`; the only symmetry in its API is `f (-x) = f x`. Radiality cannot be proved.
It is needed for `g = w` on `|x| ≥ t`: for a kernel that is only even, the mean of a harmonic function is in general not its value at the centre. The statement itself is true.
*Repair.* Use an explicit kernel. With `0 < δ < min(s, 1-s)/2`, let `η₀(y) = expNegInvGlue (δ² - ‖y‖²)`, `η = η₀ / ∫η₀`. It is `C^∞` (`expNegInvGlue.contDiff`, `contDiff_norm_sq`) [Lean, T2], `≥ 0`, positive for `|y| < δ`, zero for `|y| ≥ δ`, and depends on `|y|` only. Put `t = s + δ` and `g(x) = ∫ η(y) w(x+y) dy = ∫ η(y-x) w(y) dy`.
 1. *Equality for `|x| ≥ t`.* Let `h(z) = K(|z|^(2-d) - 1)`, harmonic on `{0}ᶜ` (`harmonicOnNhd_newtonianKernel`). `w = h` on `closedBall x δ` (there `|z| ≥ s`), and `0 ∉ closedBall x δ`. In polar coordinates (`setIntegral_ball_zero_eq_integral_Ioo`) `g(x) = ∫₀^δ r^(d-1) η(r) ∫_S h(x+rθ)dσ dr`, and `HarmonicOnNhd.integral_toSphere_eq` gives `∫_S h(x+rθ)dσ = σ(S)h(x)`. So `g(x) = h(x)∫η = h(x)`. This also removes the remark "use δ slightly smaller".
 2. *`Δg ≤ 0`*: as written, with F3.
The bump of `exists_density_of_capacity_lt` (M05) may stay a `ContDiffBump`: only evenness and support are used there.

**F2. M11, Claim 1 needs a lower bound for `quotientKernel` that `Green.lean` does not state.** *Major (interface).*
M11 says "put it in `Green.lean` if the implementer of M04 exports the formula", but implementers may not edit other modules, and `Green.lean` exports only `0 ≤ K`. Add to `Green.lean` (signature elaborates, T3; true in the numerics):
```lean
/-- The quotient kernel is bounded below for poles in the ball of radius `1 / 2`. -/
theorem exists_le_quotientKernel (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Space d, ‖x‖ ≤ 1 / 2 → ‖y‖ ≤ 1 → x ≠ y →
      c ≤ quotientKernel d x y := by
  sorry
```
*Proof.* `K = c_d(1+|y|)(1-|x|²)D(a,b)`, `(1+|y|)(1-|x|²) ≥ 3/4`; `D(a,b) ≥ p·b^(-p-1)` because `a ≤ b`; `b ≤ (1+|x||y|)² ≤ 9/4`. So `c = (3/4)c_d p (9/4)^(-p-1)`.
With it, the rest of Part A of M11 follows from the exported statements (see "Checked").

**F3. The super-mean-value property on *all* balls is needed in two modules and is stated in none.** *Major (interface).*
M04 (`Δg ≤ 0`) says "look in `Superharmonic.lean`": it is not there. M05 Part 1 says "prove this first as a separate lemma". `GreenApprox` and `LemmaOneIf` are given to different implementers and neither imports the other; `Superharmonic.lean` may not be edited. Tau Ceti has it only for `C²` functions and for its own `EReal` class. Add to `Bridge.lean`:
```lean
theorem SuperharmonicOn.integral_sphere_le_of_closedBall (hd : d ≠ 0) {U : Set (Space d)}
    {x : Space d} {s : ℝ} (hv : SuperharmonicOn v U) (hs : 0 < s) (hU : closedBall x s ⊆ U) :
    ∫ θ : sphere (0 : Space d) 1, v (x + s • (θ : Space d)) ∂volume.toSphere ≤
      (volume : Measure (Space d)).toSphere.real univ * v x := by
  sorry

theorem SuperharmonicOn.setAverage_ball_le (hd : d ≠ 0) {U : Set (Space d)} {x : Space d} {s : ℝ}
    (hv : SuperharmonicOn v U) (hs : 0 < s) (hU : closedBall x s ⊆ U) :
    ⨍ y in ball x s, v y ≤ v x := by
  sorry
```
The first is **proved** in `scratch/rv1/T3.lean` [Lean], 20 lines (`exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere`, `le_of_frontier_of_continuousWithinAt`, `HarmonicOnNhd.integral_toSphere_eq_of_continuousOn`). The second is the first one, integrated in the radius with `setIntegral_ball_zero_eq_integral_Ioo`.
The comparison principle on one ball does *not* give the second directly (`v ≥ H` goes the wrong way inside the ball); M05 should say "for each radius, then integrate". `SuperharmonicOn.integral_sphere_le` of `LemmaOneIf` is then the case `x = 0`, `U = ball 0 1`. `GreenApprox.lean` must import `PercolationDiffusion.Bridge`.

## Minor findings: hypotheses (to be changed before the freeze)

**F4. `Avoidable.exists_superharmonicOn`: `hA` is unused.** `v` is `1` on `A` by definition, and the boundary condition is used only at points of `A ∩ 𝔹`. Proved without it [Lean, T1]. Remove `(hA : A ⊆ ball 0 1)`.
Then `hA` is unused also in **`Avoidable.wienerSeries_lt_top`** [paper] (Part 3 uses only `v = 1` on `A` and the sets `A ∩ Qₖ`). Remove it, and
`⟨Avoidable.wienerSeries_lt_top hd hW hcl, avoidable_of_wienerSeries_lt_top hd hW hA hcl⟩` in `lemma1`. New signatures:
```lean
theorem Avoidable.exists_superharmonicOn (hcl : IsOpen (ball 0 1 \ A)) (h : Avoidable A) :
    -- conclusion unchanged
theorem Avoidable.wienerSeries_lt_top (hd : 3 ≤ d) (hW : IsWhitney a ℓ)
    (hcl : IsOpen (ball 0 1 \ A)) (h : Avoidable A) :
    (volume : Measure (Space d)).toSphere {τ | wienerSeries a ℓ A τ ≠ ∞} ≠ 0 := by
```
`hA` is needed in `SuperharmonicOn.avoidable`, `avoidable_of_wienerSeries_lt_top` and `lemma1`.

**F5. `IsWhitney.half_le_one_sub_norm`: `x`, `hx` are unused.** Proved without them [Lean, T1]. The blueprint leaves it open; decide now:
```lean
theorem IsWhitney.half_le_one_sub_norm (h : IsWhitney a ℓ) (hd : d ≠ 0) {k : ℕ} {y : Space d}
    (hy : y ∈ fatCube (a k) (ℓ k)) :
    ℓ k / 2 ≤ 1 - ‖y‖ ∧ 1 - ‖y‖ ≤ 7 * (√d * ℓ k) := by
```

**F6. `tsum_far_cubes_lt_top`: `hT` and `hTs` are unused** [paper]. The proof uses neither that `T` is closed (`infDist` is continuous, and `D(ξ) = 0` gives an empty range) nor that `T ⊆ 𝕊`. It uses `T ≠ ∅` (`20√dℓₖ ≤ D(aₖ)`; for `T = ∅` the sum is `0` by `x/0 = 0`). New binders: `(hd : 3 ≤ d) (hW : IsWhitney a ℓ) {T : Set (Space d)} (hne : T.Nonempty)`; same conclusion (elaborates, T3). `hne` stays: the statement is true without it, but the proof uses it.

**F7. `ofReal_greenPotential_le`: `hx` and `hsupp` are not needed.** `ballGreenKernel_le_newtonianKernel_sub` holds for all `x`, `y`, and `ofReal (∫ g) ≤ ∫⁻ ofReal g` holds for every `g`. Proved [Lean, T1] as
```lean
theorem ofReal_greenPotential_le (hd : 3 ≤ d) {f : Space d → ℝ} (hf : Measurable f)
    (hf0 : ∀ y, 0 ≤ f y) (x : Space d) :
    ENNReal.ofReal (∫ y, ballGreenKernel d x y * f y) ≤
      ENNReal.ofReal (newtonConst d) *
        potential (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x := by
```
(The written proof uses `hsupp` for integrability, but `hx` nowhere.) Practical note: `measurable_kernel.comp measurable_prodMk_left` timed out; `((measurable_const.edist measurable_id).pow_const _).inv` works.

**F8. `quotientKernel_nonneg`, `exists_quotientKernel_le`: `‖y‖ ≤ 1` is unused.** For `‖y‖ ≥ 1` the definition gives the Poisson kernel, and both statements hold for it, with the same `C = 2/(dσ_d)`. The first is proved without `hy` [Lean, T1]; the second [paper]. New signatures:
```lean
theorem quotientKernel_nonneg (hd : 3 ≤ d) (hx : ‖x‖ < 1) (hxy : x ≠ y) :
    0 ≤ quotientKernel d x y := by
theorem exists_quotientKernel_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Space d, ‖x‖ < 1 → x ≠ y →
      quotientKernel d x y ≤ C * ((1 - ‖x‖) / ‖x - y‖ ^ d) := by
```
In the proof of the second, for `‖y‖ ≥ 1` use `ballPoissonKernel_def` and `1-|x|² ≤ 2(1-|x|)`. Keep it in `continuousOn_quotientKernel` (harmless, part of the set) and in F2 (needed there).

**F9. `exists_lintegral_infDist_pow_le`: `MeasurableSet T` is not needed** [paper]. `T ⊆ {ρₖ ≥ s}`, which is closed; `lintegral_mono_set` needs no measurability. (Keep it in `exists_poissonIntegral_le`.)
```lean
theorem exists_lintegral_infDist_pow_le (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ (T : Set (sphere (0 : Space d) 1)) (k : ℕ) (s : ℝ), 0 < s →
        (∀ τ ∈ T, s ≤ infDist (τ : Space d) (cube (a k) (ℓ k))) →
        ∫⁻ τ in T, ENNReal.ofReal ((infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d)⁻¹)
          ∂volume.toSphere ≤ C * ENNReal.ofReal s⁻¹ := by
```

**F10. `IsLimitMeasure.measure_density_lt_one_ne_zero`: `hθm` is avoidable** [paper]. If `σ{θ < 1} = 0`, then `σ(T) = ∫⁻_T 1 ≤ ∫⁻_T θ ≤ Λ(val '' T)` for measurable `T`, i.e. `surfaceMeasure d ≤ Λ` (`Measure.le_iff`), hence `v x ≥ ∫ψK(x,·)dΛ ≥ ∫_S P(x,·)dσ = 1`. This is shorter than the written argument through `θσ' ≤ Λ`. Remove `hθm`, and put this proof in M05 (the written one, through `θσ'`, needs `hθm`). The call in `Avoidable.wienerSeries_lt_top` loses one argument.
```lean
theorem IsLimitMeasure.measure_density_lt_one_ne_zero (hd : 3 ≤ d) (hΛ : IsLimitMeasure v Λ)
    {θ : sphere (0 : Space d) 1 → ℝ≥0}
    (hθ : ∀ T : Set (sphere (0 : Space d) 1), MeasurableSet T →
      ∫⁻ τ in T, θ τ ∂volume.toSphere ≤ Λ (Subtype.val '' T))
    (hlt : ∃ x ∈ ball (0 : Space d) 1, v x < 1) :
    (volume : Measure (Space d)).toSphere {τ | θ τ < 1} ≠ 0 := by
```

## Minor findings: documents, library, imports

**F11. M11 cites a Tau Ceti module that is not compiled.** `contDiff_…_of_holderWith` and `laplacian_…_of_holderWith` are in `FundamentalSolution/Euclidean/Schauder`, which has no `.olean`; the build would fail as read-only. Use `contDiff_newtonianKernel_convolution`, `laplacian_newtonianKernel_convolution` and `tendsto_newtonianKernel_convolution_cocompact` of `…/Euclidean/Potential` (compiled, checked in T2). They cover `C²` data with compact support, and the limit at infinity.

**F12. Imports.** README says "Superharmonic + Capacity → Green"; `Green.lean` imports only `Capacity` and `GreenFunction.Ball`. The imports of Tau Ceti in `Superharmonic.lean` are not public, so its clients do not see them. Needed (all compiled; prefix `TauCeti.`):
* the file with the lemmas of F3: `Analysis.PDE.PoissonIntegral.Ball`, `Analysis.InnerProductSpace.Harmonic.MeanValue.Basic`, `MeasureTheory.Constructions.HaarToSphere` (checked with a `module` header, `scratch/rv1/T4.lean` [Lean]);
* `Green`: `Analysis.PDE.GreenFunction.Representation.Ball`, `…MeanValue.Basic`; `GreenApprox`: the file of F3, `…MeanValue.Basic`, `…HaarToSphere`;
* `LimitMeasure`: `Analysis.PDE.PoissonIntegral.Ball` (`integral_ballPoissonKernel`, i.e. `∫P = 1`, used twice), and `AnalysisToolkit.Sphere.Euclidean.Surface` (F15);
* `LemmaOneIf`: `…MeanValue.Basic` (F13); `SpaceWiener`: `Analysis.PDE.FundamentalSolution.Euclidean.Potential` (F11).

Say in the guide that adding imports is allowed.

**F13. M05, Part 1: the Poisson integral of `1_T`.** Delete the parenthesis "This needs harmonicity … dominated convergence". `harmonicOnNhd_ballPoissonIntegral` holds for every `g`, on the complement of the sphere; the mean value property is `HarmonicOnNhd.integral_toSphere_eq`.

**F14. M05, `exists_density`: Lebesgue points.** Replace the argument with rational `q` by `VitaliFamily.ae_tendsto_average_norm_sub (Besicovitch.vitaliFamily σ')` composed with `Besicovitch.tendsto_filterAt` (both exist; `HasBesicovitchCovering` is found by instance search, T2), for `τ ↦ (θ' τ).toReal`, integrable because `Λ` is finite. The rational argument is also correct.

**F15. M05, `exists_surfaceMeasure_closedBall_bounds`.** The toolkit lemma is in `AnalysisToolkit.Sphere.Euclidean.Surface`, not `Caps`: `exists_sphereMeasure_ball_bounds` (`c`, `C : ℝ≥0`, open balls, `0 < δ ≤ 2`) and `exists_sphereMeasure_ball_le` (all `δ > 0`). Its dimension is one less: write `d = n + 1`; `sphereMeasure n` is `volume.toSphere` on `EuclideanSpace ℝ (Fin (n+1))`. Lower bound: `ball ⊆ closedBall`; upper: `closedBall τ r ⊆ ball τ (2r)`. `PD.sphereMeasure` is another object: do not open both namespaces. The direct proof in M05 is correct; its lower bound already holds up to `r = 2`, only the upper one needs the comparison with `σ(S)`.

**F16. M04, `exists_superharmonicOn_univ`.** The first condition on `K` ("`K(r^(2-d) - 1) ≥ 2+ε`…") is written with `r`; it must hold with `r' = (1+r)/2`: `K(r'^(2-d) - 1) ≥ 2 + ε`. Delete the first version.

**F17. `Δ g` is `C^∞`** (used for `fₙ = -Δgₙ`): there is no direct lemma. `laplacian_eq_iteratedFDeriv_stdOrthonormalBasis`, `ContDiff.sum`, `ContDiff.iteratedFDeriv_right` and evaluation (`ContinuousMultilinearMap.apply`) give it: 4 lines in `scratch/rv1/T2.lean` [Lean].

**F18. Cross references.** The Lean headers cite "Step 2", "Step 4", "Step 5" of M05, and M04 cites "M05, Steps 1 and 3"; M05 has Parts 1, 2, 3. The docstring of `greenPotential_properties` says "continuous density"; the statement asks `C²` (right).

## Checked and found right
* **Kernel [paper, num for d = 3, 4, 7].** `b - a = (1-|x|²)(1-|y|²)`; `K = c_d(1+|y|)(1-|x|²)D(a,b)`, also at `y = 0` (there `b = 1`; no special case); on the sphere it is exactly the Poisson kernel; `C = 4c_dp = 2/(dσ_d)` (the numerical supremum of the ratio is `1.0000`); the bound with `κ`; `G(0,y) ≥ c_d(d-2)(1-|y|)` for `y ≠ 0`.
* **Junk values.** At `y = x` the kernel is a finite *negative* number (`0 - corrector`). Every statement excludes `x = y`, has a factor that vanishes near the pole, or integrates against Lebesgue measure. `χ/(1-|y|)` is `0/0 = 0` on the sphere and continuous. Outside the closed ball `Λ` is null, so the Bochner integrals in `IsLimitMeasure` are of bounded functions, a.e. continuous data on a compact set: integrable. `capacity_le` is consistent for `Q = ∅` and for `δ > 1` (the hypothesis then forces `Q = ∅`). `infDist` to a cube is never the junk `0`: the sides are positive. `d = 0` is harmless in `Bridge`.
* **`Bridge`**: both proofs; the converse needs `A ⊆ 𝔹` (points of `A` on the sphere would add boundary conditions).
* **`GreenApprox`**: the three open sets cover `ℝᵈ` and `w` agrees on the overlaps; the strict form `g - (c/2d)|x-x₀|²`; `eq_greenPotential`; the diagonal choice `rₙ`, `εₙ` (error `2εₙ`).
* **Part 1**: localization constant `(8√d)^(d-2)`; support in `s/8 + s/8`; `κ = 2(√d+1)`; `Hₖ` and the sum at `0`; `pₖ(x) ≤ C'_r pₖ(0)`; the final choice `h₀/4 + h₀/4 < h₀`.
* **Part 2**: bounded masses; weak limit along an ultrafilter; uniformity on `Q` by joint continuity (`1-χ` vanishes near the diagonal); `δ - 2η ≥ δ/2`; constant `2c_d/δ`; `measure_singleton`; shells (`2^(d-1-j)`, sum `≤ 2^dε`); `C' = C(1+(α+1)/β)^d`.
* **Part 3**: `α = 21`, `β = 1/(40√d)`; measurability of `T(j,m)`; near cubes (`(C/δ)Λ(Q*ₖ)`, bounded overlap with `R = R(d)`); far cubes; `D(ξ) ≥ 3s`, `D(y) ≥ ⅔D(ξ)`, inner integral `½`.
* **Interfaces.** All four fields of `IsLimitMeasure` follow from the hypotheses of `exists_isLimitMeasure`. `exists_density` uses only finiteness and support; `measure_singleton` and `measure_density_lt_one_ne_zero` use `integral_le`; the near cubes use `capacity_le`. This is enough for Lemma 1, and, with F2, for Part A of M11 (`integral_le` with pole `z'` and at `0`, `capacity_le` with `δ = 1/2`, no atoms). The outputs of `exists_tendsto_greenPotential` are the inputs of `exists_isLimitMeasure`.
* **Library.** The Mathlib and Tau Ceti lemmas named in M01, M04 and M05 exist with the needed hypotheses, in compiled modules (T2 for the main ones, `grep` for the others). `HasCompactSupport.contDiff_convolution_right` has no invariance hypothesis on the measure, as M05 hoped.

## Not checked
The `sorry` statements were not proved in Lean, except those marked [Lean]. The statements of `Capacity.lean` and `Whitney.lean` were used as given (rv2). In M11 only Part A was read, and only for the interfaces (rv3).

## State of the working tree at the end of the review
Read, not rebuilt as a whole. F4–F9 are applied as proposed, `hθm` (F10) is removed, F3 is in the new `SuperharmonicTools.lean`, F11 is done in `SpaceWiener.lean`. F2 is there with the hypothesis `3/4 ≤ ‖y‖` instead of `x ≠ y`, which is what Claim 1 needs; its proof by compactness is a good alternative.
**Still open:** the texts of M01, M04 and M05 were not changed yet. The important ones are F1 (the kernel of `exists_mollification` in M04) and F10 (the proof in M05 still uses the measurability of `θ`); also F13–F17. `LimitMeasure.lean` still lacks the import of `PoissonIntegral.Ball`.
