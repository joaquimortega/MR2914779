/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Capacity
public import TauCeti.Analysis.PDE.GreenFunction.Ball

/-!
# Estimates for the Green kernel of the unit ball

The Green kernel is `TauCeti.ballGreenKernel`, the Poisson kernel `TauCeti.ballPoissonKernel`. The
quotient `G(x, y) / (1 - |y|)` extends continuously to the sphere, by the Poisson kernel.
Blueprint: `blueprint/M04_Green.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {x y : Space d}

/-- The constant `1 / (d (d - 2) σ_d)` of the Newtonian kernel. -/
def newtonConst (d : ℕ) : ℝ :=
  ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Space d) 1))⁻¹

/-- The constant of the Newtonian kernel is positive. -/
theorem newtonConst_pos (hd : 3 ≤ d) : 0 < newtonConst d := by
  sorry

/-- The Newtonian kernel with a natural exponent. -/
theorem newtonianKernel_eq (hd : 3 ≤ d) (x : Space d) :
    newtonianKernel d x = newtonConst d * (‖x‖ ^ (d - 2))⁻¹ := by
  sorry

/-- The quotient of the Green kernel by the distance of `y` to the sphere, extended to the sphere
by the Poisson kernel. -/
def quotientKernel (d : ℕ) (x y : Space d) : ℝ :=
  if ‖y‖ < 1 then ballGreenKernel d x y / (1 - ‖y‖) else ballPoissonKernel d x y

/-- The quotient kernel is nonnegative. -/
theorem quotientKernel_nonneg (hd : 3 ≤ d) (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    0 ≤ quotientKernel d x y := by
  sorry

/-- The quotient kernel is continuous off the diagonal, up to the sphere in `y`. -/
theorem continuousOn_quotientKernel (hd : 3 ≤ d) :
    ContinuousOn (fun p : Space d × Space d ↦ quotientKernel d p.1 p.2)
      {p | ‖p.1‖ < 1 ∧ ‖p.2‖ ≤ 1 ∧ p.1 ≠ p.2} := by
  sorry

/-- The upper bound `G(x, y) ≤ C (1 - |x|) (1 - |y|) / |x - y|^d`, for the quotient kernel. -/
theorem exists_quotientKernel_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Space d, ‖x‖ < 1 → ‖y‖ ≤ 1 → x ≠ y →
      quotientKernel d x y ≤ C * ((1 - ‖x‖) / ‖x - y‖ ^ d) := by
  sorry

/-- The Green kernel dominates a multiple of the Newtonian kernel for points whose distance is not
much larger than their distances to the sphere. -/
theorem exists_mul_newtonianKernel_le (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Space d, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y →
      ‖x - y‖ ≤ κ * (1 - ‖x‖) → ‖x - y‖ ≤ κ * (1 - ‖y‖) →
      c * (‖x - y‖ ^ (d - 2))⁻¹ ≤ ballGreenKernel d x y := by
  sorry

/-- The Green kernel with pole at the centre is comparable with `1 - |y|` away from the pole; from
below everywhere. -/
theorem exists_mul_one_sub_le_ballGreenKernel_zero (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Space d, ‖y‖ < 1 → y ≠ 0 →
      c * (1 - ‖y‖) ≤ ballGreenKernel d 0 y := by
  sorry

/-- The Green potential of a continuous nonnegative density with compact support in the ball is
continuous on the closed ball, vanishes on the sphere, and is nonnegative and superharmonic in the
ball. -/
theorem greenPotential_properties (hd : 3 ≤ d) {f : Space d → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : ∀ y, 0 ≤ f y) (hsupp : tsupport f ⊆ ball 0 1) :
    ContinuousOn (fun x ↦ ∫ y, ballGreenKernel d x y * f y) (closedBall 0 1) ∧
      (∀ x ∈ sphere (0 : Space d) 1, ∫ y, ballGreenKernel d x y * f y = 0) ∧
      (∀ x ∈ ball (0 : Space d) 1, 0 ≤ ∫ y, ballGreenKernel d x y * f y) ∧
      SuperharmonicOn (fun x ↦ ∫ y, ballGreenKernel d x y * f y) (ball 0 1) := by
  sorry

/-- The Green potential of a density is at most a multiple of its Newtonian potential. -/
theorem ofReal_greenPotential_le (hd : 3 ≤ d) {f : Space d → ℝ} (hf : Continuous f)
    (hf0 : ∀ y, 0 ≤ f y) (hsupp : tsupport f ⊆ ball 0 1) (hx : ‖x‖ < 1) :
    ENNReal.ofReal (∫ y, ballGreenKernel d x y * f y) ≤
      ENNReal.ofReal (newtonConst d) *
        potential (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x := by
  sorry

end PD
