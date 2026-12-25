/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.CubeEstimate
public import PercolationDiffusion.SpaceCubes

/-!
# Consequences of the assumptions of Section 5

The versions in space of the lemmas of `Admissible.lean`. Blueprint: `blueprint/M11_Space.md`,
Part B.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {φ ν : Space d → ℝ}

/-- Harnack chains in space: the values of `φ` and of `ν` are comparable at the end points of a
segment that is not long in comparison with the distance to the origin, along the whole segment. -/
theorem AdmissibleInSpace.exists_comparable (h : AdmissibleInSpace φ ν) (R : ℝ) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Space d, dist x y ≤ R * (1 + ‖x‖) →
      (∀ z ∈ segment ℝ x y, κ * (1 + ‖x‖) ≤ 1 + ‖z‖) →
        φ y ≤ C * φ x ∧ φ x ≤ C * φ y ∧ ν y ≤ C * ν x ∧ ν x ≤ C * ν y := by
  sorry

/-- The geometry of an obstacle with centre `p` that meets a cube at `y`: `z` is on the segment. -/
theorem norm_bounds_of_radius_le {c b : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) (hb : 0 ≤ b) {p y z : Space d}
    (hz : dist p z ≤ dist p y) (hy : dist p y ≤ c * ‖p‖ + b) :
    dist p y ≤ (c + b) * (1 + ‖p‖) ∧ (1 - c) / (1 + b) * (1 + ‖p‖) ≤ 1 + ‖z‖ ∧
      1 + ‖y‖ ≤ (2 + b) * (1 + ‖p‖) := by
  have h1 : ‖p‖ ≤ ‖z‖ + dist p z := by
    rw [dist_eq_norm]; simpa using norm_add_le z (p - z)
  have h2 : ‖y‖ ≤ ‖p‖ + dist p y := by
    rw [dist_comm, dist_eq_norm]; simpa using norm_add_le p (y - p)
  have hp := norm_nonneg p
  have hzn := norm_nonneg z
  refine ⟨by nlinarith, ?_, by nlinarith⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

namespace AdmissibleInSpace

/-- `φ` and `ν` are comparable at the points of one cube, and at the centres of the obstacles that
meet the cube; these centres are not far from the cube. -/
theorem exists_comparable_hatSet (h : AdmissibleInSpace φ ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
      ∀ x ∈ cube (spaceCorner q) (3 ^ q.1),
      ∀ p ∈ hatSet univ φ (cube (spaceCorner q) (3 ^ q.1)) ∪ cube (spaceCorner q) (3 ^ q.1),
        φ p ≤ C * φ x ∧ φ x ≤ C * φ p ∧ ν p ≤ C * ν x ∧ ν x ≤ C * ν p ∧
          dist p x ≤ C * 3 ^ q.1 := by
  sorry

/-- The bound for `|x|² φ^(d-2) ν` at all points, in terms of the sides of the cubes. -/
theorem exists_mul_le (h : AdmissibleInSpace φ ν) :
    ∃ M : ℝ, 0 < M ∧ ∀ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
      ∀ x ∈ cube (spaceCorner q) (3 ^ q.1),
        ((3 : ℝ) ^ q.1) ^ 2 * φ x ^ (d - 2) * ν x ≤ M := by
  sorry

/-- The mean measure is finite on compact sets. -/
theorem intensity_lt_top (h : AdmissibleInSpace φ ν) {K : Set (Space d)} (hc : IsCompact K) :
    intensity univ ν K < ∞ := by
  sorry

/-- The centres of the obstacles that meet a compact set lie in a compact set. -/
theorem exists_hatSet_subset (h : AdmissibleInSpace φ ν) {Q : Set (Space d)}
    (hc : IsCompact Q) : ∃ K : Set (Space d), IsCompact K ∧ hatSet univ φ Q ⊆ K := by
  sorry

/-- The sets `Q̂` of the cubes have bounded overlap. -/
theorem exists_encard_hatSet_le (h : AdmissibleInSpace φ ν) :
    ∃ n : ℕ, ∀ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
      {q' : ℕ × {m : Fin d → Fin 3 // m ≠ 1} |
        (hatSet univ φ (cube (spaceCorner q') (3 ^ q'.1)) ∩
          hatSet univ φ (cube (spaceCorner q) (3 ^ q.1))).Nonempty}.encard ≤ n := by
  sorry

/-- The archipelago of a regular realisation is closed. -/
theorem isClosed_archipelago (h : AdmissibleInSpace φ ν) {ξ : Measure (Space d)}
    (hξ : IsRegularIn univ ξ) : IsClosed (archipelago univ φ ξ) := by
  sorry

end AdmissibleInSpace

end PD
