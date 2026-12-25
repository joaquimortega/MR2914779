/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Bridge
public import PercolationDiffusion.Green
public import PercolationDiffusion.Whitney
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Lemma 1, first half: a finite Wiener-type series implies avoidability

If `W(A, τ) < ∞` for the points `τ` of a set `T` of positive measure on the sphere, then `A` is
avoidable. The superharmonic function that shows it is `1 - h + ∑ₖ Hₖ pₖ`: here `h` is the harmonic
measure of `T`, `Hₖ` its supremum on the cube `Qₖ` and `pₖ` a Green potential with `pₖ ≥ 1` on
`A ∩ Qₖ`. Blueprint: `blueprint/M05_LemmaOne.md`, Part 1.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology ContDiff

namespace PD

variable {d : ℕ} {A E : Set (Space d)} {a : ℕ → Space d} {ℓ : ℕ → ℝ} {r : ℝ}

/-- The neighbourhood of radius `ℓ / 4` of the cube with side `ℓ`. -/
def fatCube (a : Space d) (ℓ : ℝ) : Set (Space d) := cthickening (ℓ / 4) (cube a ℓ)

/-- The fat Whitney cubes lie in the ball, at a distance to the sphere comparable with their
sides. -/
theorem IsWhitney.half_le_one_sub_norm (h : IsWhitney a ℓ) (hd : d ≠ 0) {k : ℕ} {y : Space d}
    (hy : y ∈ fatCube (a k) (ℓ k)) :
    ℓ k / 2 ≤ 1 - ‖y‖ ∧ 1 - ‖y‖ ≤ 7 * (√d * ℓ k) := by
  have hl := h.pos k
  have h1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd)
  rw [fatCube, (isCompact_cube _ _).cthickening_eq_biUnion_closedBall (by positivity)] at hy
  simp only [mem_iUnion, mem_closedBall, dist_eq_norm] at hy
  obtain ⟨z, hz, hyz⟩ := hy
  have h2 := h.diam_le k z hz
  have h3 := h.one_sub_norm_le hz
  have h4 := abs_le.1 (abs_norm_sub_norm_le y z)
  constructor <;> nlinarith

/-- A compact subset `E` of a cube of side `ℓ` has a smooth density `g ≥ 0`, carried by the fat
cube, with mass at most `C cap E` (up to an error) and Newtonian potential at least `1` on `E`. -/
theorem exists_density_of_capacity_lt (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (b : Space d) (s : ℝ) (E : Set (Space d)) (t : ℝ≥0), 0 < s →
      E ⊆ cube b s → IsCompact E → capacity E < t →
      ∃ g : Space d → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 ≤ g y) ∧ tsupport g ⊆ fatCube b s ∧
        ∫⁻ y, ENNReal.ofReal (g y) ≤ C * t ∧
        ∀ x ∈ E, 1 ≤ potential (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x := by
  sorry

/-- The Poisson integral of the indicator of `T`, on the cube `Qₖ`: it is at most
`C ∫_T ℓₖ / ρₖ(τ)^d dτ`. -/
theorem exists_poissonIntegral_le (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ (T : Set (sphere (0 : Space d) 1)), MeasurableSet T → ∀ k, ∀ x ∈ cube (a k) (ℓ k),
        ENNReal.ofReal (ballPoissonIntegral (T.indicator 1) x) ≤
          C * ∫⁻ τ in T, ENNReal.ofReal (ℓ k / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d)
            ∂volume.toSphere := by
  sorry

/-- The Wiener-type series is a measurable function of the point of the sphere. -/
theorem measurable_wienerSeries (a : ℕ → Space d) (ℓ : ℕ → ℝ) (A : Set (Space d)) :
    Measurable (wienerSeries a ℓ A) := by
  sorry

/-- **Lemma 1, first half.** If the Wiener-type series of `A` is finite on a set of positive measure
of the sphere, then `A` is avoidable. -/
theorem avoidable_of_wienerSeries_lt_top (hd : 3 ≤ d) (hW : IsWhitney a ℓ) (hA : A ⊆ ball 0 1)
    (hcl : IsOpen (ball 0 1 \ A))
    (h : (volume : Measure (Space d)).toSphere {τ | wienerSeries a ℓ A τ ≠ ⊤} ≠ 0) :
    Avoidable A := by
  sorry

end PD
