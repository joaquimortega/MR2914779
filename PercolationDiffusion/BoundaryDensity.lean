/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.LimitMeasure
public import AnalysisToolkit.Sphere.Euclidean.Surface

/-!
# The boundary density of a limit measure

The kernel integrals of the limit measure `Λ` near the sphere, by differentiation of `Λ` with
respect to the surface measure. Blueprint: `blueprint/M05_LemmaOne.md`, Part 2.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {v : Space d → ℝ} {Λ : Measure (Space d)}

/-- The surface measure of the unit sphere, as a measure on `ℝᵈ`. -/
def surfaceMeasure (d : ℕ) : Measure (Space d) :=
  (volume : Measure (Space d)).toSphere.map Subtype.val

/-- The surface measure of `closedBall τ r` is comparable with `r^(d-1)`. -/
theorem exists_surfaceMeasure_closedBall_bounds (hd : 3 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ τ ∈ sphere (0 : Space d) 1, ∀ r, 0 < r → r ≤ 2 →
      c * r ^ (d - 1) ≤ (surfaceMeasure d).real (closedBall τ r) ∧
        (surfaceMeasure d).real (closedBall τ r) ≤ C * r ^ (d - 1) := by
  sorry

/-- The kernel lemma: if the mass of the finite measure `m` in the balls around `τ` is
`o(r^(d-1))`, then `∫ s / (|y - τ| + s)^d dm(y) → 0` as `s → 0⁺`. -/
theorem tendsto_lintegral_kernel (hd : 3 ≤ d) {m : Measure (Space d)} [IsFiniteMeasure m]
    {τ : Space d}
    (h : Tendsto (fun r : ℝ ↦ m.real (closedBall τ r) / r ^ (d - 1)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s : ℝ ↦ ∫⁻ y, ENNReal.ofReal (s / (dist y τ + s) ^ d) ∂m) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- The boundary density of `Λ`: there are `θ ≥ 0` on the sphere with `θ σ ≤ Λ`, such that for
almost every `τ` the kernel integrals away from the pole have upper limit at most `θ τ` as the pole
tends to `τ` in a cone. The aperture of the cone is `α`, and "away from the pole" is
`β (1 - |x|) ≤ |x - y|`. -/
theorem IsLimitMeasure.exists_density (hd : 3 ≤ d) (hΛ : IsLimitMeasure v Λ) :
    ∃ θ : sphere (0 : Space d) 1 → ℝ≥0, Measurable θ ∧
      (∀ T : Set (sphere (0 : Space d) 1), MeasurableSet T →
        ∫⁻ τ in T, θ τ ∂volume.toSphere ≤ Λ (Subtype.val '' T)) ∧
      ∀ᵐ τ : sphere (0 : Space d) 1 ∂volume.toSphere, ∀ α β ε : ℝ, 0 < β → 0 < ε →
        ∃ η > (0 : ℝ), ∀ x ∈ ball (0 : Space d) 1, 1 - ‖x‖ < η →
          dist x τ ≤ α * (1 - ‖x‖) → ∀ ψ : Space d → ℝ, Continuous ψ → (∀ y, 0 ≤ ψ y) →
          (∀ y, ψ y ≤ 1) → (∀ y, dist x y < β * (1 - ‖x‖) → ψ y = 0) →
            ∫ y, ψ y * quotientKernel d x y ∂Λ ≤ θ τ + ε := by
  sorry

/-- If `v` is less than `1` somewhere, its boundary density is less than `1` on a set of positive
measure. -/
theorem IsLimitMeasure.measure_density_lt_one_ne_zero (hd : 3 ≤ d) (hΛ : IsLimitMeasure v Λ)
    {θ : sphere (0 : Space d) 1 → ℝ≥0}
    (hθ : ∀ T : Set (sphere (0 : Space d) 1), MeasurableSet T →
      ∫⁻ τ in T, θ τ ∂volume.toSphere ≤ Λ (Subtype.val '' T))
    (hlt : ∃ x ∈ ball (0 : Space d) 1, v x < 1) :
    (volume : Measure (Space d)).toSphere {τ | θ τ < 1} ≠ 0 := by
  sorry

end PD
