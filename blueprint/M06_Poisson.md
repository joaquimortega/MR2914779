# M06 — The Poisson process
File `Poisson.lean`. Source: Tau Ceti `Probability/PointProcess/Poisson/{Basic,Construction,Independence,Simplicity,IntegerValued,Intensity}`, `MeasureTheory/Measure/IntegerValued/Atomic`.
* `isPoissonProcess_iff`: `TauCeti.Probability.isPoissonRandomMeasure_iff.symm` (the definition of Tau Ceti is not exposed).
* `exists_isPoissonProcess`: `P = Λ.poissonLaw`, `isPoissonRandomMeasure_poissonLaw`. `sigmaFinite_intensity`: `SigmaFinite.withDensity_ofReal` for the restricted volume.
* `isProbabilityMeasure`: apply the definition to `n = 1`, `A = ∅`: a random variable has a law that is a probability (`HasLaw`), and the image measure of `P` has the mass of `P`. Or Tau Ceti.
* `lintegral_apply`: Tau Ceti `IsPoissonRandomMeasure.lintegral_apply` (also for `Λ E = ∞`).
* `lintegral_lintegral`: `Measure.lintegral_bind`-type: `f ↦ ∫∫f dN dP` and `∫f dΛ` agree on indicators, are additive and pass to monotone limits: `Measurable.ennreal_induction`; or `Measure.bind P N = Λ` by `Measure.ext` and `lintegral_bind`.
* `measure_apply_ne_zero`: the law of `N E` is the image of `poissonMeasure (Λ E)`; `P{N E = 0} = e^(-Λ E)`; complement.
* `iIndepFun_restrict`: Tau Ceti `IsPoissonRandomMeasure.iIndepFun_restrict` (check whether the index is general; otherwise `iIndepFun` is a statement on finite subsets).
* `ae_isRegularIn`: Tau Ceti `ae_isIntegerValued`: a.s. `N ω` is integer valued (s-finite). Exhaust `D` by compacts `Kₙ ⊆ interior Kₙ₊₁` with union `D`: `Λ Kₙ < ∞` gives `N ω Kₙ < ∞` a.s. for all `n`; each compact `K ⊆ D` is in some `Kₙ`. For an integer valued measure, locally finite in `D`: atoms have integer mass, so `≥ 1` (`IsIntegerValued.one_le_apply`, `IsIntegerValued.finite_inter_positiveSingletons`, `IsPoissonRandomMeasure.ae_sigmaFinite`); in `K` there are at most `ξ(K)` of them;
  `apply_eq_zero` (null set iff no atoms): `IsIntegerValued.measure_eq_zero_iff_disjoint_positiveSingletons`. This field is asked for all measurable `E ⊆ ℝᵈ`, not only in `D`: read the hypotheses of the Tau Ceti lemma (s-finite, integer valued); a.s. σ-finiteness of `N ω` on `ℝᵈ` comes from the σ-finiteness of `Λ` (a countable measurable partition with `Λ(Eᵢ) < ∞`, so `N ω Eᵢ < ∞` a.s.).

## Implementation notes
* `lintegral_lintegral` is Campbell's formula of Tau Ceti (`IsPoissonRandomMeasure.intensity_eq` and `Measure.lintegral_intensity`).
* `measure_apply_ne_zero` is proved from the law of `N E`. Tau Ceti has the void probability
  (`IsPoissonRandomMeasure.measureReal_apply_eq_zero_eq_exp`, file `Poisson/Laplace.lean`), but that module is not compiled here.
