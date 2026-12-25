/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.LemmaOne
public import PercolationDiffusion.SpaceCubes
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential

/-!
# The Wiener criterion at infinity

A closed subset `A` of `ℝᵈ` is avoidable if and only if the series (21) is finite. The paper quotes
this from the literature. Blueprint: `blueprint/M11_Space.md`, Part A.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology Convolution

namespace PD

variable {d : ℕ} {A : Set (Space d)}

/-- An avoidable closed set carries a superharmonic function on `ℝᵈ` with values in `[0, 1]`, equal
to `1` on the set, and with infimum `0`. -/
theorem AvoidableInSpace.exists_superharmonicOn (hA : IsClosed A)
    (h : AvoidableInSpace A) :
    ∃ v : Space d → ℝ, SuperharmonicOn v univ ∧ (∀ x, 0 ≤ v x) ∧ (∀ x, v x ≤ 1) ∧
      (∀ x ∈ A, v x = 1) ∧ ∀ ε > (0 : ℝ), ∃ x, v x < ε := by
  sorry

/-- A superharmonic function with infimum at most `0` is small at some point of every large
shell. -/
theorem SuperharmonicOn.exists_shell_lt (hd : d ≠ 0) {v : Space d → ℝ}
    (hv : SuperharmonicOn v univ) (hinf : ∀ ε > (0 : ℝ), ∃ x, v x < ε) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ x : Space d, R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R ∧ v x < ε := by
  sorry

/-- The Newtonian potential of a smooth nonnegative density with compact support is a continuous
superharmonic function on `ℝᵈ` that tends to `0` at infinity. -/
theorem newtonianPotential_properties (hd : 3 ≤ d) {g : Space d → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : ∀ y, 0 ≤ g y) (hc : HasCompactSupport g) :
    SuperharmonicOn (fun x ↦ ∫ y, newtonianKernel d (x - y) * g y) univ ∧
      (∀ x, 0 ≤ ∫ y, newtonianKernel d (x - y) * g y) ∧
      Tendsto (fun x ↦ ∫ y, newtonianKernel d (x - y) * g y) (Bornology.cobounded (Space d))
        (𝓝 0) := by
  have e : (fun x ↦ ∫ y, newtonianKernel d (x - y) * g y) = newtonianKernel d ⋆ g := by
    funext x
    simpa only [smul_eq_mul] using (convolution_lsmul_swap (𝕜 := ℝ) (μ := volume)
      (f := newtonianKernel d) (g := g) (x := x)).symm
  have hC : ContDiff ℝ 2 (newtonianKernel d ⋆ g) :=
    contDiff_newtonianKernel_convolution (k := 2) hg hc
  have hL : Δ (newtonianKernel d ⋆ g) = -g :=
    laplacian_newtonianKernel_convolution (by omega) (by omega) hg hc
  refine ⟨⟨(e ▸ hC.continuous).continuousOn, fun x _ ↦ ?_⟩,
    fun x ↦ integral_nonneg fun y ↦ ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hn : ContDiff ℝ 2 (-(newtonianKernel d ⋆ g)) := hC.neg
    have := le_setAverage_ball_of_laplacian_nonneg (μ := volume) (x₀ := x) (R := s)
      hn.contDiffOn hn.continuous.continuousOn (fun y _ ↦ by
        rw [laplacian_neg, hL]; simpa using hg0 y) hs
    rw [show (⨍ y in ball x s, (-(newtonianKernel d ⋆ g)) y) =
      -⨍ y in ball x s, (newtonianKernel d ⋆ g) y from integral_neg _] at this
    have e' := fun z ↦ congrFun e z
    simp only [e']
    simpa using this
  · refine mul_nonneg ?_ (hg0 y)
    rw [newtonianKernel_eq hd]
    exact mul_nonneg (newtonConst_pos hd).le (by positivity)
  · rw [e, Metric.cobounded_eq_cocompact]
    exact tendsto_newtonianKernel_convolution_cocompact hd hc

/-- The first half of the criterion. -/
theorem avoidableInSpace_of_wienerSeries (hd : 3 ≤ d) (hA : IsClosed A)
    (h : wienerSeriesAtInfinity A ≠ ∞) : AvoidableInSpace A := by
  sorry

/-- The second half of the criterion. -/
theorem AvoidableInSpace.wienerSeries_ne_top (hd : 3 ≤ d) (hA : IsClosed A)
    (h : AvoidableInSpace A) : wienerSeriesAtInfinity A ≠ ∞ := by
  sorry

/-- **The Wiener criterion at infinity**: a closed subset `A` of `ℝᵈ` is avoidable if and only if
the series (21) is finite. -/
theorem avoidableInSpace_iff (hd : 3 ≤ d) (hA : IsClosed A) :
    AvoidableInSpace A ↔ wienerSeriesAtInfinity A ≠ ∞ :=
  ⟨AvoidableInSpace.wienerSeries_ne_top hd hA, avoidableInSpace_of_wienerSeries hd hA⟩

end PD
