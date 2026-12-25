# Referee report rv2 — capacity, Whitney cubes, Poisson process, Lemma 3, Proposition 1

Scope: `Capacity`, `Whitney`, `Poisson`, `RandomCapacity`, `CubeEstimate`, `Admissible`, `PropositionOne` (.lean) with M02, M03, M06, M07, M08.
Method: every statement and every proof step by hand against the PDF; grep of the pinned Mathlib and Tau Ceti; numerics for the constant `κ` and for the `N` of the paper; Lean tests in `scratch/rv2/{A,B,D,E,F,G,H}.lean`
(they import the skeletons, so they use the other statements of the modules, still `sorry`, as black boxes). `A.lean` has one intended failure (`T_iff'`, see F2), `H.lean` two (F2, F17); the others have no error.

## Verdicts
| Module | Verdict |
|---|---|
| M02 `Capacity` | accept after F1 (two unused hypotheses); the statements are true, (18) is faithful, the proof is correct |
| M03 `Whitney` | accept after F1 (one unused hypothesis); true, faithful, proof correct |
| M06 `Poisson` | accept after F1 (one unused hypothesis) and F2 (`Iff.rfl` does not compile) |
| M07 `RandomCapacity` | accept after F1 (six unused hypotheses in two theorems) |
| M08 `CubeEstimate`, `Admissible`, `PropositionOne` | accept after F1 (three unused hypotheses); true, faithful, proof correct; small additions to the text |

No false statement was found. **Blockers: none. Majors: F1, F2.** The rest is minor.

## Majors

### F1. Unused hypotheses (major: must be settled before the freeze)
`GUIDE_impl` tells the implementer to *stop* on an unused hypothesis, and the unused-variable linter reports the named ones as soon as the `sorry` is gone. Each case below was tested in Lean without the hypothesis, except where noted.

| Declaration | Unused | Why |
|---|---|---|
| `measure_le_mul_capacity` | `hd` | `edist x y < ∞` always, so the kernel `(edist x y ^ (d-2))⁻¹` is `≠ 0` for every `d`; nothing else uses `d`. (M02 says "`d ≥ 3`: the kernel is `> 0`"; `d` is not needed.) Test `B.lean`, `T_measure_le` |
| `capacity_smul` | `hd` | the scaling of the kernel holds for every exponent. Test `B.lean`, `T_smul_le` and `G.lean` (the equality) |
| `IsWhitney.finite_le_side` | `hd` | `volume (cube) = ofReal (ℓ^d) ≥ ofReal (η^d) > 0` also for `d = 0`. Test `B.lean`, `T_finite` |
| `sigmaFinite_intensity` | `hν` | the Mathlib instance `SigmaFinite.withDensity_ofReal` takes an arbitrary `f`. Test `A.lean`, `T_sigmaFinite` |
| `capFunctional_restrict_hatSet` | `hD`, `hφ`, `hQ` | `Measure.restrict_eq_self` needs only `s ⊆ t`. Test `A.lean`, `T_restrict` |
| `capacity_archipelago_inter_le` | `hD`, `hφ`, `hQ` | `lintegral_mono_set` and `lintegral_finset` need no measurability of `Q̂` or `φ`. Test `A.lean`, `T_inter_le` |
| `aemeasurable_capacity` | `hd` | `capFunctional_eq_capacity`, `ae_isRegularIn`, `exists_hatSet_subset` do not have it. Test `F.lean`, `T_aemeas` |
| `exists_mul_le_lintegral_capacity` | `Measurable φ`, `Measurable ν` (inside the `∀`: the linter is silent, but they are superfluous) | the deterministic part holds for every `φ`; σ-finiteness, `withDensity_apply` and `setLIntegral_mono'` need only measurable *sets*. Test `E.lean`: the measure-theoretic part (`T_lower`, `T_upper`, `T_random`) |

Proposed text. All of it is compiled in `scratch/rv2/G.lean` (namespace `PD.New`), with proofs except for `exists_mul_le_lintegral_capacity`; the proofs there can be reused:
```lean
-- Capacity.lean
theorem measure_le_mul_capacity [SFinite ν] {C : ℝ≥0} (h : ∀ x, potential ν x ≤ C)
    (E : Set (Space d)) : ν E ≤ C * capacity E := by

theorem capacity_smul {α : ℝ} (hα : 0 < α) (E : Set (Space d)) :
    capacity (α • E) = ENNReal.ofReal (α ^ (d - 2)) * capacity E := by

-- Whitney.lean, namespace IsWhitney
theorem finite_le_side (h : IsWhitney a ℓ) {η : ℝ} (hη : 0 < η) :
    {k | η ≤ ℓ k}.Finite := by

-- Poisson.lean
/-- The mean measure with a real density is σ-finite. -/
theorem sigmaFinite_intensity (D : Set (Space d)) (ν : Space d → ℝ) :
    SigmaFinite (intensity D ν) := by

-- RandomCapacity.lean
theorem capFunctional_restrict_hatSet (D : Set (Space d)) (φ : Space d → ℝ) (Q : Set (Space d))
    (ξ : Measure (Space d)) :
    capFunctional D φ Q (ξ.restrict (hatSet D φ Q)) = capFunctional D φ Q ξ := by

theorem capacity_archipelago_inter_le (hd : 3 ≤ d) (hφ0 : ∀ p ∈ D, 0 ≤ φ p)
    {K : Set (Space d)} (hK : IsCompact K) (hKD : K ⊆ D) (hQK : hatSet D φ Q ⊆ K)
    (hξ : IsRegularIn D ξ) :
    capacity (archipelago D φ ξ ∩ Q) ≤
      ∫⁻ p in hatSet D φ Q, ENNReal.ofReal (φ p ^ (d - 2)) ∂ξ := by

-- CubeEstimate.lean
theorem exists_mul_le_lintegral_capacity (hd : 3 ≤ d) (B C M : ℝ) (hB : 0 < B) (hC : 0 < C)
    (hM : 0 < M) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (D : Set (Space d)) (φ ν : Space d → ℝ) (b : Space d) (s φ₀ ν₀ : ℝ),
      IsOpen D → (∀ K ⊆ D, IsCompact K → intensity D ν K < ∞) →
      0 < s → cube b s ⊆ D → 0 < φ₀ → 0 ≤ ν₀ → φ₀ ≤ B * s → s ^ 2 * φ₀ ^ (d - 2) * ν₀ ≤ M →
      (∀ p ∈ cube b s, φ₀ ≤ φ p) → (∀ p ∈ cube b s, ν₀ ≤ ν p) → (∀ p ∈ cube b s, ν p ≤ C * ν₀) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure (Space d)),
        IsPoissonProcess P N (intensity D ν) →
        c * ENNReal.ofReal (φ₀ ^ (d - 2)) * intensity D ν (cube b s) ≤
          ∫⁻ ω, capacity (archipelago D φ (N ω) ∩ cube b s) ∂P := by

-- PropositionOne.lean
theorem aemeasurable_capacity (h : Admissible φ ν) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Space d)}
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) {Q : Set (Space d)}
    (hQ : IsCompact Q) (hQb : Q ⊆ ball 0 1) :
    AEMeasurable (fun ω ↦ capacity (archipelago (ball 0 1) φ (N ω) ∩ Q)) P := by
```
Text to change with them: M02 `measure_le_mul_capacity` (delete "`d ≥ 3`:"), M06 `sigmaFinite_intensity`, M07 last two items (name `Measure.restrict_eq_self`, `lintegral_mono_set`, `lintegral_finset`). No other blueprint proof depends on the removed hypotheses.

*Outside my part, same defect by reading (not tested):* `exists_independent_groups` and `tsum_mul_capacity_zero_one` (M09) have `hd : 3 ≤ d`, and no step of M09 for them uses it.

### F2. M06, `isPoissonProcess_iff`: the proposed proof does not compile (major for a literal implementer)
`Iff.rfl` fails: "definitions were not unfolded because their definition is not exposed: `TauCeti.Probability.IsPoissonRandomMeasure`" (`A.lean`, `T_iff'`). The constructor `⟨h.1, h.2.1, h.2.2⟩` fails too, for the same reason (`H.lean`). What works (`T_iff`):
```lean
TauCeti.Probability.isPoissonRandomMeasure_iff.symm
```
The statement is right (the definition of `Defs.lean` is the same text).

## Minor

* **F3. M02, integrability for the ball potentials.** `potential_restrict_ball_of_le_dist` and `exists_potential_restrict_ball_le` have to pass from a Bochner integral to `∫⁻`; the integrability lemma of Tau Ceti (`integrableOn_ball_newtonianKernel_sub`) is `private`. Repair, one line: for `R > 0`, `d ≥ 3` both explicit values are `> 0`, so `Integrable.of_integral_ne_zero` applies. Also say that `newtonianKernel d 0 = 0` while the kernel of `potential` is `∞` at the pole: the two agree off one point, a `volume`-null set.
* **F4. M02, integrability for the sphere.** It is public in the same file: `integrable_toSphere_newtonianKernel_sub_smul` (for every `n` and `R ≥ 0`). The paragraph "If the integrability on `|x| = R` is not available" can be deleted. Points are null by `MeasureTheory.Measure.toSphere_singleton` (Tau Ceti, `MeasureTheory/Constructions/HaarToSphere`). Name the imports to add to `Capacity.lean`: `TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.ShellPotential`, `….BallPotential` (both compiled). `newtonianKernel` is not exposed: use `newtonianKernel_def`. `newtonConst` is defined in `Green.lean`, which imports `Capacity`: it is not available here.
* **F5. M02, order of declarations.** The proof of (18) quotes `cap B(yᵢ,ρᵢ) = ρᵢ^(d-2)`, but `capacity_ball` stands after (18). Move `capacity_ball` before the last section, or say that only `≤` is used (`capacity_mono ball_subset_closedBall`, `capacity_closedBall`).
* **F6. M02, (18), infinite `I`.** The reduction to finite `I` is not necessary: `ν = Measure.sum (fun i : I ↦ ofReal (ρᵢ^(d-2)) • sphereMeasure …)` is s-finite, `potential_sum` holds for every index type, and `measure_le_mul_capacity` needs only `SFinite ν`. Shorter for the implementer.
* **F7. M02, `lowerSemicontinuous_potential`.** `lintegral_liminf_le` of the pinned Mathlib is for every countably generated filter, so it applies to `𝓝 x` directly, with `lowerSemicontinuousAt_iff_le_liminf`; no sequences.
* **F8. M03, `exists_isWhitney`.** Tau Ceti has the maximal dyadic cubes: `TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset` (family `T` of pairs (level, position), levels `≤ N`; gives `T' ⊆ T`, pairwise disjoint, with every cube of `T` inside a cube of `T'`), and `dyadicCube_subset_or_disjoint`, `closure_dyadicCube`. Take `T` = good cubes of level `≤ 0` and `N = 0` (Tau Ceti: level `k`, side `2^k`, so `k = -n`). The father of a cube `q ∈ T'` of level `< 0` is not in `T`: otherwise it lies in some `q' ∈ T'`, which meets `q`, so `q' = q`, and the volumes contradict. The file `DyadicCube` is compiled; `DyadicCube/Euclidean` is **not** (do not import it, or compile it first). `DyadicCube/Whitney` is about frequency shells and does not help.
* **F9. M03, `d ≠ 0`.** `IsWhitney a ℓ` implies `d ≠ 0` (all cubes would be the whole space, with interiors that are not disjoint). So `hd` in `exists_encard_neighbours_le`, `weight_comparable`, `exists_encard_hatSet_le` is redundant, but the written proofs use it (`√d > 0`): harmless, keep it. If you prefer to delete it, add `IsWhitney.ne_zero`. Also redundant for the truth but used by the written proofs, keep them: `0 < n` in `exists_mul_card_le_capacity` (`n = 0`: `J = ∅`), `0 < r` in `potential_restrict_ball_of_le_dist` (`r ≤ 0`: both sides `0`), `hd` in `capacity_lt_top` (`d ≤ 2`: capacity `≤ 1`).
* **F10. M08, `lemma3`, lower bound.** `φ₀ = φ(x)/C ≤ φ(x)` needs `C ≥ 1`, and `exists_comparable` gives only `0 < C`. Add: "replace `C` by `max C 1`" (or `x = y` in `exists_comparable`). Say also that `φ₀ ≤ φ(p)`, `ν₀ ≤ ν(p)` for `p ∈ Q` is `exists_comparable` with `x` and `p` exchanged, `R = 1` (`|x-p| ≤ √dℓ ≤ δ(x), δ(p)`).
* **F11. M08, `exists_mul_le`.** Fix the "-ish": take `r₀ ∈ [0,1)` (replace by `max r₀ 0`), `R = r₀/(1-r₀)`; for `|x| ≤ r₀`: `|x-0| ≤ r₀ ≤ R(1-|x|)` and `r₀ ≤ R = R(1-|0|)`.
* **F12. M08, `exists_mul_le_lintegral_capacity`.** Write the choice of `η`: `η = min(1, κ^(1/m)/B)` gives `ηB ≤ κ^(1/m)`, hence `X ≥ κ(ηB)^(-m) ≥ 1`. And the choice of `κ` in the deterministic part: `κ = min(1, 4^(-m), σ_d(4√d)^(-d), (σ_d2^d d)^(-m/2))` satisfies (i), (ii), (iii) (checked also numerically, `d = 3, 4, 5, 8, 12, 20`, `n = 1, 2, 3, 10`).
* **F13. Types in corners.** In `cubeCenter`, `spaceCorner` and in the corner of `exists_mul_card_le_capacity` some subterms are elaborated at the type `(fun x ↦ ℝ) i` (e.g. `s / (↑n : (fun x ↦ ℝ) i)`). It is correct and `field_simp; ring` still works on it, but `rw` and `norm_cast` may not see it. An ascription repairs it: `WithLp.toLp 2 fun i ↦ (b i + s / n * ((j i : ℝ) + 3 / 8) : ℝ)`, `(a i + ℓ / 2 : ℝ)`, and the same in `spaceCorner`.
* **F14. `IsRegularIn.finite_atoms`** follows from `lt_top` and `one_le` (infinitely many atoms of mass `≥ 1` in `K` give `ξ K = ∞`). Harmless in a conclusion; keep it. In M06 name `IsPoissonRandomMeasure.ae_sigmaFinite`, `IsIntegerValued.one_le_apply`, `IsIntegerValued.finite_inter_positiveSingletons`: they give the σ-finiteness, `one_le` and `finite_atoms` directly.
* **F15. Docstring of `archipelago_subset`**: "of a regular realisation" → "of every realisation" (there is no such hypothesis, and none is needed).
* **F16. NOTEBOOK, candidate.** Proof of Proposition 1, p. 1993: "the radius function is approximately constant on each Whitney cube by (5)". Two points of `Q` can be at distance up to `diam Q ≤ 1-|x|`, and (5) covers only `|x-y| < (1-|x|)/2`; one needs a chain (a clarification of the kind of Corrections 3, for the same reason as `exists_comparable`). Corrections 1, 2, 3 of the NOTEBOOK are right: the `N` of p. 1994 without the integer part is `0.25` for `φ₀ = ℓ/2` and `0.125` for `φ₀ = ℓ` (computed for `d = 3, 4, 5, 8, 12, 20`), so `N = 0` really occurs; pp. 1992–1993 say that the constants depend only on the dimension.

* **F17. Names and imports.** `EuclideanSpace.measurableEquiv` (M03) does not exist in the pinned Mathlib: write `(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm`; the volume lemma is `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp` (also `PiLp.volume_preserving_toLp`, `PiLp.volume_preserving_ofLp`). `IsIntegerValued.measure_eq_zero_iff_disjoint_positiveSingletons` and `finite_inter_positiveSingletons` are not visible through the present imports of `Poisson.lean`: add `public import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic` (compiled).
* **F18. Interface: two lemmas called `capacity_le`.** M05 and M11 cite "`capacity_le` with `Q`, `E`, `χ`, `δ`": it is the field `IsLimitMeasure.capacity_le` of `LimitMeasure.lean`, not `PD.capacity_le` of `Capacity.lean`. No clash in Lean; write the full name in M05 and M11.

## Checked and found right
**Statements.** All declarations of the seven files, with the degenerate cases:
* `d ≤ 2` (kernel `= 1`, `potential μ x = μ univ`, `cap E = 1` for `E ≠ ∅`) in the theorems without `3 ≤ d`: `mul_capacity_le`, `capacity_iUnion_le`, `exists_isOpen_capacity_lt`, `exists_countable_isOpen_capacity` are true; `capacity_ball` is false for `d ≤ 2`, `r = 0`, so its `hd` is necessary.
* `t = ∞` in `mul_capacity_le` (`∞·0 = 0` is the right value); `C = 0` in `measure_le_mul_capacity`; `r = 0` in `capacity_closedBall`, `capacity_ball`; `r ≤ 0` in `sphereMeasure`; `R ≤ 0` in `exists_potential_restrict_ball_le`; arbitrary, not s-finite measures in `lowerSemicontinuous_potential`, `potential_*`, `capacity`.
* empty cubes and `ℓ < 0`, `ℓ = 0`, `d = 0` in the section "Cubes"; `f` not measurable and `μ` arbitrary (`≪ volume`) in `lintegral_ball_eq_tsum` (`lintegral_iUnion₀` has no hypothesis on `f`); `R < 0` in `exists_encard_neighbours_le`, `exists_comparable`.
* `Λ E = ∞`, `Λ` not σ-finite in `lintegral_apply`, `lintegral_lintegral`, `iIndepFun_restrict` (Tau Ceti: any index type, no σ-finiteness).
* `J = ∅`, arbitrary `ξ` in `exists_mul_card_le_capacity`; `ν₀ = 0`, `ν < 0` off `Q` in `exists_mul_le_lintegral_capacity`.
* Casts: elaborated with `pp.coercions.types`; `1/d`, `2/d` in (18) are real divisions, `Fin n → ℕ → ℝ`, `κ : ℝ≥0 → ℝ` are as intended.

**(18).** Statement as printed (balls in a ball of radius 1, `ρ ≤ 1/√(σ_d2^d)`, radii `σ_d^(-1/d)ρ^(1-2/d)`, disjoint). Proof: `|B(yᵢ,rᵢ)| = ρᵢ^(d-2)`; the condition on `ρᵢ` is exactly `2ρᵢ ≤ rᵢ`; (a), (b), (c) and the constant `C + 2^(d-2)` are right; `c = C⁻¹`-type constant is positive and depends on `d` only.

**Deterministic lower bound.** (i) `ρ ≤ s/(4n) < 3s/(8n)`; (ii) `R' ≤ 1/(4√d n) < ½·3/(4√d n)`; (iii); centres at distance `≥ 3s/(4n)`; the scaled cube in a closed ball of radius `1/2`; scaling by `α^(-m)`.

**Repair of `N = 0`.** Correct: `n ≥ 1`, `n^dρ^m ≤ κs^m`, `Λ(Q''ⱼ) ≤ C'M` (here `d - m = 2` gives `s²ρ^mν₀`), `1-e^(-u) ≥ u/(1+u)`, final constant `cc'4^(-d)C^(-1)η^m`. The dependence on `B, C, M` is the one stated.

**`IsRegularIn` almost surely.** Correct: a.s. integer valued and σ-finite for σ-finite `Λ`; `measure_eq_zero_iff_disjoint_positiveSingletons` (standard Borel, σ-finite, integer valued) gives `apply_eq_zero` for all sets, not only in `D`; openness of `D` is used for the exhaustion with `Kₙ ⊆ interior Kₙ₊₁`.

**`capFunctional`.** Both inequalities; measurability; the use of `K` and of `finite_atoms`.

**Whitney.** All constants (`5`, `2`, `2^d/d`, `100d`, `N`); existence (`1-|z| < 2√dℓ` for the father, `≤ 4√dℓ` on `Q`; generation 0; infinite index set).

**Admissible, Lemma 3, Proposition 1.** Harnack chain, bound from (7), `Q̂` in a compact set, overlap with `R = 2c/(1-c)`, openness of `Ω_𝒫`, comparability on `Q̂`, uniformity of the constant in the decomposition, `k`, `x`, `τ` and the process (one constant for each universe, as the docstring says).

**Faithfulness.** (5), (6), (7), (13), (17), (18), the Whitney condition `diam ≤ dist ≤ 4 diam`, Lemma 3 and Proposition 1 agree with the PDF. The capacity is the dual formula, equal to the classical capacity on Borel sets, with the normalisation of (18).

**Library names.** `H.lean` has a `#check` for the Mathlib and Tau Ceti lemmas and definitions named in the five documents and in this report: they exist, with the exceptions of F17; the hypotheses are the ones assumed, with the exceptions F2 and F3.

**Interfaces.** The other modules cite from this part `mul_capacity_le`, `exists_encard_neighbours_le` (M05), `capacity_smul` (M11), `capFunctional_restrict_hatSet`, `iIndepFun_restrict`, `ae_isRegularIn`, `exists_hatSet_subset`, `exists_encard_hatSet_le`, `intensity_lt_top` (M09): the uses agree with the statements, also after F1. No duplicates among the seven files.

## Not checked
* No complete Lean proof of the main estimates (Newton's theorem, (18), the κ lemma, `exists_isWhitney`, Lemma 3): checked by hand only.
* `aemeasurable_capacity` and the other tests rely on the `sorry`ed statements of the same modules.
* The classical equality of the dual formula with the equilibrium definition (stated in the NOTEBOOK as not formalized).
