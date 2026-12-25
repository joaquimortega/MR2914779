/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Defs

/-!
# Whitney decompositions of the unit ball

Consequences of `IsWhitney`, which are used for every decomposition, and the existence of a
decomposition. Blueprint: `blueprint/M03_Whitney.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {a : ℕ → Space d} {ℓ : ℕ → ℝ} {k : ℕ} {x y : Space d}

/-! ### Cubes -/

/-- The centre of the cube with lowest corner `a` and side `ℓ`. -/
def cubeCenter (a : Space d) (ℓ : ℝ) : Space d := WithLp.toLp 2 fun i ↦ (a i + ℓ / 2 : ℝ)

/-- The neighbourhood of radius `ℓ / 4` of the cube with side `ℓ`. -/
def fatCube (a : Space d) (ℓ : ℝ) : Set (Space d) := cthickening (ℓ / 4) (cube a ℓ)

/-- Cubes are compact. -/
theorem isCompact_cube (a : Space d) (ℓ : ℝ) : IsCompact (cube a ℓ) := by
  sorry

/-- The volume of a cube. -/
theorem volume_cube {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a : Space d) :
    volume (cube a ℓ) = ENNReal.ofReal (ℓ ^ d) := by
  sorry

/-- The boundary of a cube is a null set. -/
theorem volume_cube_diff_interior (a : Space d) (ℓ : ℝ) :
    volume (cube a ℓ \ interior (cube a ℓ)) = 0 := by
  sorry

/-- The diameter of a cube is `√d ℓ`. -/
theorem dist_le_of_mem_cube {a : Space d} {ℓ : ℝ} (hx : x ∈ cube a ℓ) (hy : y ∈ cube a ℓ) :
    dist x y ≤ √d * ℓ := by
  sorry

/-- A cube contains the ball of radius `ℓ / 2` around its centre. -/
theorem closedBall_cubeCenter_subset (a : Space d) (ℓ : ℝ) :
    closedBall (cubeCenter a ℓ) (ℓ / 2) ⊆ cube a ℓ := by
  sorry

/-! ### Consequences of the definition -/

namespace IsWhitney

/-- The cubes lie in the ball. -/
theorem subset_ball (h : IsWhitney a ℓ) (k : ℕ) : cube (a k) (ℓ k) ⊆ ball 0 1 := by
  sorry

/-- On a Whitney cube, `1 - |x| ≤ 5 diam Q`. -/
theorem one_sub_norm_le (h : IsWhitney a ℓ) (hx : x ∈ cube (a k) (ℓ k)) :
    1 - ‖x‖ ≤ 5 * (√d * ℓ k) := by
  sorry

/-- `diam Q ≤ ρ(τ)`: the distance from a cube to a point of the sphere. -/
theorem le_infDist (h : IsWhitney a ℓ) (k : ℕ) (τ : sphere (0 : Space d) 1) :
    √d * ℓ k ≤ infDist (τ : Space d) (cube (a k) (ℓ k)) := by
  sorry

/-- `|x - τ| ≤ 2 ρ(τ)` for `x` in the cube. -/
theorem dist_le_two_mul_infDist (h : IsWhitney a ℓ) (hx : x ∈ cube (a k) (ℓ k))
    (τ : sphere (0 : Space d) 1) : dist x τ ≤ 2 * infDist (τ : Space d) (cube (a k) (ℓ k)) := by
  sorry

/-- Integrals over the ball are sums of integrals over the cubes. -/
theorem lintegral_ball_eq_tsum (h : IsWhitney a ℓ) (μ : Measure (Space d)) (hμ : μ ≪ volume)
    (f : Space d → ℝ≥0∞) :
    ∫⁻ x in ball 0 1, f x ∂μ = ∑' k, ∫⁻ x in cube (a k) (ℓ k), f x ∂μ := by
  sorry

/-- Bounded overlap: a cube has at most `N` neighbours `Qⱼ` with points `x ∈ Qⱼ`, `y ∈ Qₖ` whose
distance is at most `R` times their distances to the sphere; `N` depends only on `d` and `R`. -/
theorem exists_encard_neighbours_le (hd : d ≠ 0) (R : ℝ) :
    ∃ N : ℕ, ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ → ∀ k,
      {j | ∃ x ∈ cube (a j) (ℓ j), ∃ y ∈ cube (a k) (ℓ k),
        dist x y ≤ R * (1 - ‖x‖) ∧ dist x y ≤ R * (1 - ‖y‖)}.encard ≤ N := by
  sorry

/-- Only finitely many cubes have side at least `η > 0`. -/
theorem finite_le_side (h : IsWhitney a ℓ) {η : ℝ} (hη : 0 < η) :
    {k | η ≤ ℓ k}.Finite := by
  have hv (k : ℕ) : volume (interior (cube (a k) (ℓ k))) = ENNReal.ofReal (ℓ k ^ d) := by
    rw [← volume_cube (h.pos k).le (a k)]
    refine le_antisymm (measure_mono interior_subset) ?_
    calc _ ≤ volume (interior (cube (a k) (ℓ k)) ∪
            (cube (a k) (ℓ k) \ interior (cube (a k) (ℓ k)))) :=
          measure_mono fun x hx ↦ by by_cases h : x ∈ interior (cube (a k) (ℓ k)) <;> simp [h, hx]
      _ ≤ _ := (measure_union_le _ _).trans (by rw [volume_cube_diff_interior, add_zero])
  refine (Measure.finite_const_le_meas_of_disjoint_iUnion volume
    (ε := ENNReal.ofReal (η ^ d)) (by simpa using pow_pos hη d)
    (As := fun k ↦ interior (cube (a k) (ℓ k)))
    (fun k ↦ isOpen_interior.measurableSet) (fun j k hjk ↦ h.disjoint j k hjk) ?_).subset ?_
  · refine ((measure_mono (iUnion_subset fun k ↦ interior_subset.trans ?_)).trans_lt
      (measure_ball_lt_top (x := (0 : Space d)) (r := 1))).ne
    exact h.subset_ball k
  · intro k hk
    simp only [mem_ofPred_eq, hv]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hη.le hk d)

/-- The weight `ℓ² / ρ(τ)^d` of the series (13) is comparable with
`(1 - |x|²)² / |x - τ|^d` for `x` in the cube. -/
theorem weight_comparable (d : ℕ) (hd : d ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ k, ∀ x ∈ cube (a k) (ℓ k), ∀ τ : sphere (0 : Space d) 1,
        ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d
            ≤ C * ((1 - ‖x‖ ^ 2) ^ 2 / ‖x - τ‖ ^ d) ∧
          (1 - ‖x‖ ^ 2) ^ 2 / ‖x - τ‖ ^ d
            ≤ C * (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) := by
  sorry

end IsWhitney

/-! ### Existence -/

/-- **Whitney decompositions of the unit ball exist.** -/
theorem exists_isWhitney (hd : d ≠ 0) :
    ∃ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ := by
  sorry

end PD
