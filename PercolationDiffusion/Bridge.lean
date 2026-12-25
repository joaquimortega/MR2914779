/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Superharmonic

/-!
# Avoidable sets and superharmonic functions on the whole ball

A relatively closed subset `A` of the unit ball is avoidable if and only if there is a continuous
superharmonic function on the *whole* ball with values in `[0, 1]`, equal to `1` on `A` and less
than `1` somewhere. Blueprint: `blueprint/M01_Bridge.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace PD

variable {d : ℕ} {A : Set (Space d)} {v : Space d → ℝ}

/-- An avoidable set carries a superharmonic function on the whole ball which is `1` on the set and
smaller than `1` somewhere. -/
theorem Avoidable.exists_superharmonicOn (hA : A ⊆ ball 0 1) (hcl : IsOpen (ball 0 1 \ A))
    (h : Avoidable A) :
    ∃ v : Space d → ℝ, SuperharmonicOn v (ball 0 1) ∧ (∀ x ∈ ball (0 : Space d) 1, 0 ≤ v x) ∧
      (∀ x ∈ ball (0 : Space d) 1, v x ≤ 1) ∧ (∀ x ∈ A, v x = 1) ∧
      ∃ x ∈ ball (0 : Space d) 1, v x < 1 := by
  sorry

/-- A nonnegative superharmonic function on the ball, at least `1` on `A` and less than `1`
somewhere, shows that `A` is avoidable. -/
theorem SuperharmonicOn.avoidable (hA : A ⊆ ball 0 1) (hv : SuperharmonicOn v (ball 0 1))
    (h0 : ∀ x ∈ ball (0 : Space d) 1, 0 ≤ v x) (h1 : ∀ x ∈ A, 1 ≤ v x)
    (hlt : ∃ x ∈ ball (0 : Space d) 1, v x < 1) : Avoidable A := by
  sorry

end PD
