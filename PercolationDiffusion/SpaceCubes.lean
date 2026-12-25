/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Whitney

/-!
# The cubes of Section 5

The cubes `cube (spaceCorner q) (3 ^ q.1)` fill the space outside the central cube of side `1`, and
their distance to the origin is comparable with their side.
Blueprint: `blueprint/M11_Space.md`, first paragraph.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {x : Space d} {q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}}

/-- The central cube, of side `1`. -/
def centralCube (d : ℕ) : Set (Space d) := cube (WithLp.toLp 2 fun _ ↦ (-(1 / 2) : ℝ)) 1

/-- On the cube with side `3^j` the norm is comparable with `3^j`. -/
theorem norm_bounds_of_mem_spaceCube (hx : x ∈ cube (spaceCorner q) (3 ^ q.1)) :
    (3 : ℝ) ^ q.1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2 * √d * 3 ^ q.1 := by
  sorry

/-- On the fat cube with side `3^j` the norm is comparable with `3^j`. -/
theorem norm_bounds_of_mem_fatCube (hx : x ∈ fatCube (spaceCorner q) (3 ^ q.1)) :
    (3 : ℝ) ^ q.1 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * √d * 3 ^ q.1 := by
  sorry

/-- For given positive constants, a bounded number of the cubes have a side comparable with a given
number. -/
theorem exists_encard_side_le (d : ℕ) (c C : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, ∀ t : ℝ, 0 < t →
      {q : ℕ × {m : Fin d → Fin 3 // m ≠ 1} | c * t ≤ 3 ^ q.1 ∧ (3 : ℝ) ^ q.1 ≤ C * t}.encard
        ≤ n := by
  sorry

/-- Integrals outside the central cube are sums of integrals over the cubes. -/
theorem lintegral_compl_centralCube (f : Space d → ℝ≥0∞) :
    ∫⁻ x in (centralCube d)ᶜ, f x =
      ∑' q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
        ∫⁻ x in cube (spaceCorner q) (3 ^ q.1), f x := by
  sorry

/-- The cubes and the central cube cover the space. -/
theorem centralCube_union_iUnion :
    centralCube d ∪ ⋃ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}, cube (spaceCorner q) (3 ^ q.1) =
      univ := by
  sorry

end PD
