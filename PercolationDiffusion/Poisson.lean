/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Defs
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued
public import TauCeti.Probability.PointProcess.Poisson.Intensity
public import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic

/-!
# The Poisson point process

`IsPoissonProcess` is `TauCeti.Probability.IsPoissonRandomMeasure`. This file collects what the
paper uses of the process: its existence, the mean number of points, the probability that a set has
no point, the independence of the restrictions to disjoint sets, and the fact that almost every
realisation is locally finite and is determined by its atoms.
The process is the one of Carroll, O'Donovan and Ortega-Cerdà, *On Lundh's percolation diffusion*,
p. 1989. Everything is deduced from the Poisson random measures of Tau Ceti.
Blueprint: `blueprint/M06_Poisson.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  {N : Ω → Measure X} {Λ : Measure X}

/-- The definition of `Defs.lean` is the one of Tau Ceti. -/
theorem isPoissonProcess_iff :
    IsPoissonProcess P N Λ ↔ TauCeti.Probability.IsPoissonRandomMeasure P N Λ :=
  TauCeti.Probability.isPoissonRandomMeasure_iff.symm

/-- **Existence of the Poisson process** with a given σ-finite mean measure: there is a probability
measure `P` on the space of the measures on `X` for which the identity is such a process. -/
theorem exists_isPoissonProcess (Λ : Measure X) [SigmaFinite Λ] :
    ∃ P : Measure (Measure X), IsPoissonProcess P id Λ := by
  refine ⟨Λ.poissonLaw, isPoissonProcess_iff.2 ?_⟩
  exact MeasureTheory.Measure.isPoissonRandomMeasure_poissonLaw Λ

/-- The mean measure with a real density is σ-finite. -/
theorem sigmaFinite_intensity (D : Set (Space d)) (ν : Space d → ℝ) :
    SigmaFinite (intensity D ν) := by
  unfold intensity; infer_instance

namespace IsPoissonProcess

/-- The sample space is a probability space. -/
theorem isProbabilityMeasure (h : IsPoissonProcess P N Λ) : IsProbabilityMeasure P := by
  exact (isPoissonProcess_iff.1 h).isProbabilityMeasure

/-- The expected number of points of a set. -/
theorem lintegral_apply (h : IsPoissonProcess P N Λ) {E : Set X} (hE : MeasurableSet E) :
    ∫⁻ ω, N ω E ∂P = Λ E := by
  exact (isPoissonProcess_iff.1 h).lintegral_apply hE

/-- The expected value of a sum over the points (Campbell's formula). -/
theorem lintegral_lintegral (h : IsPoissonProcess P N Λ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P = ∫⁻ x, f x ∂Λ := by
  have h' := isPoissonProcess_iff.1 h
  rw [← h'.intensity_eq, Measure.lintegral_intensity h'.measurable.aemeasurable hf.aemeasurable]

/-- The probability that a set contains a point of the process is `1 - exp (- Λ E)`. -/
theorem measure_apply_ne_zero (h : IsPoissonProcess P N Λ) {E : Set X} (hE : MeasurableSet E)
    (hfin : Λ E ≠ ∞) :
    P {ω | N ω E ≠ 0} = ENNReal.ofReal (1 - Real.exp (-(Λ E).toReal)) := by
  have := h.isProbabilityMeasure
  have hlaw := (isPoissonProcess_iff.1 h).hasLaw hE hfin.lt_top
  have hm : Measurable fun ω ↦ N ω E := (Measure.measurable_coe hE).comp h.1
  have h0 : P {ω | N ω E = 0} = ENNReal.ofReal (Real.exp (-(Λ E).toReal)) := by
    change P ((fun ω ↦ N ω E) ⁻¹' {0}) = _
    rw [← Measure.map_apply hm (measurableSet_singleton _), hlaw.map_eq,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by
      ext n
      simp
    rw [this, ← ofReal_measureReal, poissonMeasure_real_singleton]
    simp [ENNReal.toReal]
  have hc : {ω | N ω E ≠ 0} = {ω | N ω E = 0}ᶜ := rfl
  have hs : MeasurableSet {ω | N ω E = 0} := hm (measurableSet_singleton 0)
  rw [hc, prob_compl_eq_one_sub hs, h0, ENNReal.ofReal_sub _ (Real.exp_pos _).le,
    ENNReal.ofReal_one]

/-- The restrictions of the process to disjoint sets are independent. -/
theorem iIndepFun_restrict (h : IsPoissonProcess P N Λ) {ι : Type*} {E : ι → Set X}
    (hE : ∀ i, MeasurableSet (E i)) (hd : Pairwise (Function.onFun Disjoint E)) :
    iIndepFun (fun i ω ↦ (N ω).restrict (E i)) P := by
  exact (isPoissonProcess_iff.1 h).iIndepFun_restrict hE hd

end IsPoissonProcess

/-- A realisation is *regular* in the open set `D` if it has finite mass on the compact subsets of
`D`, and a measurable set has mass `0` if and only if it contains no atom. -/
structure IsRegularIn (D : Set (Space d)) (ξ : Measure (Space d)) : Prop where
  /-- Compact subsets of `D` have finite mass. -/
  lt_top : ∀ K ⊆ D, IsCompact K → ξ K < ∞
  /-- The atoms of `ξ` in `K` are finitely many. -/
  finite_atoms : ∀ K ⊆ D, IsCompact K → {p ∈ K | ξ {p} ≠ 0}.Finite
  /-- Atoms have mass at least `1`. -/
  one_le : ∀ p, ξ {p} ≠ 0 → 1 ≤ ξ {p}
  /-- A set without atoms is a null set. -/
  apply_eq_zero : ∀ E, MeasurableSet E → (∀ p ∈ E, ξ {p} = 0) → ξ E = 0

/-- Almost every realisation of a Poisson process is regular in the open set `D`, if the mean
measure is finite on the compact subsets of `D`. -/
theorem IsPoissonProcess.ae_isRegularIn {N : Ω → Measure (Space d)} {Λ : Measure (Space d)}
    [SigmaFinite Λ] (h : IsPoissonProcess P N Λ) {D : Set (Space d)} (hD : IsOpen D)
    (hΛ : ∀ K ⊆ D, IsCompact K → Λ K < ∞) : ∀ᵐ ω ∂P, IsRegularIn D (N ω) := by
  have h' := isPoissonProcess_iff.1 h
  have : LocallyCompactSpace D := hD.locallyCompactSpace
  let K := CompactExhaustion.choice D
  have hK (n : ℕ) : IsCompact (Subtype.val '' K n) :=
    (K.isCompact n).image continuous_subtypeVal
  have hfin (n : ℕ) : ∀ᵐ ω ∂P, N ω (Subtype.val '' K n) < ∞ :=
    h'.ae_lt_top (hK n).measurableSet (hΛ _ (Subtype.coe_image_subset _ _) (hK n))
  filter_upwards [h'.ae_isIntegerValued, h'.ae_sigmaFinite, ae_all_iff.2 hfin]
    with ω hint hσ hω
  have hlt : ∀ C ⊆ D, IsCompact C → N ω C < ∞ := by
    intro C hCD hC
    have hC' : IsCompact (Subtype.val ⁻¹' C : Set D) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hCD]
      exact hC
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hC'
    refine (measure_mono fun p hp ↦ ?_).trans_lt (hω n)
    exact ⟨⟨p, hCD hp⟩, hn hp, rfl⟩
  refine ⟨hlt, fun C hCD hC ↦ ?_, fun p hp ↦ hint.one_le_apply hp, fun E _ hE ↦ ?_⟩
  · refine (hint.finite_inter_positiveSingletons (hlt C hCD hC).ne).subset fun p hp ↦ ?_
    exact ⟨hp.1, ((N ω).mem_positiveSingletons_iff p).2 hp.2⟩
  · rw [hint.measure_eq_zero_iff_disjoint_positiveSingletons]
    exact disjoint_left.2 fun p hp hp' ↦ ((N ω).mem_positiveSingletons_iff p).1 hp' (hE p hp)

end PD
