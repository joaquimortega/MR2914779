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
that Lemma 1 needs: an upper bound for the kernel integrals, and a bound for capacities.
Blueprint: `blueprint/M05_LemmaOne.md`, Part 2.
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

end PD
