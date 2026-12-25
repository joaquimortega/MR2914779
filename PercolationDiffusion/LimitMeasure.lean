/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Green
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# A superharmonic function and its limit measure

From the Green potentials `G fₙ → v` of `GreenApprox.lean` one gets a finite measure `Λ` on the
closed ball, a weak limit of `(1 - |y|) fₙ(y) dy`. It plays the role of the Riesz measure of `v` and
of its boundary measure at the same time. This file constructs `Λ` and gives the two properties
that Lemma 1 needs: an upper bound for the kernel integrals, and a bound for capacities. The second
part studies the kernel integrals near the sphere, by differentiation of `Λ` with respect to the
surface measure. Blueprint: `blueprint/M05_LemmaOne.md`, Part 2.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {v : Space d → ℝ} {Λ : Measure (Space d)}

/-- `Λ` is a limit measure of `v`: (a) the integrals of the quotient kernel with pole `x` against
`Λ`, away from `x`, are at most `v x`; (b) if the part of `v` that comes from the complement of a
cut-off `χ` is at most `1 - δ` on a compact set `Q`, then the set where `v ≥ 1` in `Q` has
capacity at most `C δ⁻¹ ∫ χ(y) / (1 - |y|) dΛ(y)`, with `C = 2 newtonConst d`. -/
structure IsLimitMeasure (v : Space d → ℝ) (Λ : Measure (Space d)) : Prop where
  /-- `Λ` is finite. -/
  isFiniteMeasure : IsFiniteMeasure Λ
  /-- `Λ` is carried by the closed ball. -/
  compl_closedBall : Λ (closedBall 0 1)ᶜ = 0
  /-- The kernel integrals are at most `v`. -/
  integral_le : ∀ x ∈ ball (0 : Space d) 1, ∀ ψ : Space d → ℝ, Continuous ψ → (∀ y, 0 ≤ ψ y) →
    (∀ y, ψ y ≤ 1) → (∀ᶠ y in 𝓝 x, ψ y = 0) →
      ∫ y, ψ y * quotientKernel d x y ∂Λ ≤ v x
  /-- The bound for the capacity. -/
  capacity_le : ∀ (Q E : Set (Space d)) (χ : Space d → ℝ) (δ : ℝ), IsCompact Q → E ⊆ Q →
    Q ⊆ ball 0 1 → Continuous χ → (∀ y, 0 ≤ χ y) → (∀ y, χ y ≤ 1) → tsupport χ ⊆ ball 0 1 →
    (∀ᶠ y in 𝓝ˢ Q, χ y = 1) → 0 < δ → (∀ x ∈ E, 1 ≤ v x) →
    (∀ x ∈ Q, ∫ y, (1 - χ y) * quotientKernel d x y ∂Λ ≤ 1 - δ) →
      capacity E ≤ ENNReal.ofReal (2 * newtonConst d / δ * ∫ y, χ y / (1 - ‖y‖) ∂Λ)

/-- If Green potentials of nonnegative densities converge to `v`, locally uniformly in the ball,
then `v` has a limit measure. -/
theorem exists_isLimitMeasure (hd : 3 ≤ d) {f : ℕ → Space d → ℝ} (hf : ∀ n, Continuous (f n))
    (hf0 : ∀ n y, 0 ≤ f n y) (hsupp : ∀ n, tsupport (f n) ⊆ ball 0 1)
    (hlim : ∀ r < 1, TendstoUniformlyOn (fun n x ↦ ∫ y, ballGreenKernel d x y * f n y) v atTop
      (closedBall 0 r)) :
    ∃ Λ : Measure (Space d), IsLimitMeasure v Λ := by
  sorry

/-- If `v ≤ 1`, a limit measure of `v` has no atoms in the ball. -/
theorem IsLimitMeasure.measure_singleton (hd : 3 ≤ d) (hΛ : IsLimitMeasure v Λ)
    (h1 : ∀ x ∈ ball (0 : Space d) 1, v x ≤ 1) {x : Space d} (hx : x ∈ ball (0 : Space d) 1) :
    Λ {x} = 0 := by
  sorry

/-! ### Behaviour near the sphere -/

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
