/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.CubeEstimate
public import PercolationDiffusion.Whitney

/-!
# Consequences of the assumptions (5), (6) and (7)

The radius function and the intensity are comparable on a Whitney cube and on the set `Q̂` of the
centres of the obstacles that meet it, the quantity in (7) is bounded in the whole ball, and the
archipelago of almost every realisation is relatively closed in the ball.
Blueprint: `blueprint/M08_LemmaThree.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {φ ν : Space d → ℝ} {a : ℕ → Space d} {ℓ : ℕ → ℝ} {k : ℕ}

namespace Admissible

/-- The constant of condition (6), in the form in which it is used. -/
theorem exists_radius_le (h : Admissible φ ν) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x ∈ ball (0 : Space d) 1, φ x ≤ c * (1 - ‖x‖) := by
  sorry

/-- Harnack chains: the values of `φ` and of `ν` are comparable at points of the ball whose distance
is at most `R` times their distances to the sphere. -/
theorem exists_comparable (h : Admissible φ ν) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ ball (0 : Space d) 1, ∀ y ∈ ball (0 : Space d) 1,
      dist x y ≤ R * (1 - ‖x‖) → dist x y ≤ R * (1 - ‖y‖) → φ y ≤ C * φ x ∧ ν y ≤ C * ν x := by
  sorry

/-- Condition (7) gives a bound in the whole ball: `(1 - |x|)² φ(x)^(d-2) ν(x) ≤ M`. -/
theorem exists_mul_le (h : Admissible φ ν) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ ball (0 : Space d) 1, (1 - ‖x‖) ^ 2 * φ x ^ (d - 2) * ν x ≤ M := by
  sorry

/-- The mean measure is finite on the compact subsets of the ball. -/
theorem intensity_lt_top (h : Admissible φ ν) {K : Set (Space d)} (hK : K ⊆ ball 0 1)
    (hc : IsCompact K) : intensity (ball 0 1) ν K < ∞ := by
  sorry

/-- The centres of the obstacles that meet a compact subset of the ball lie in a compact subset. -/
theorem exists_hatSet_subset (h : Admissible φ ν) {Q : Set (Space d)} (hQ : Q ⊆ ball 0 1)
    (hc : IsCompact Q) :
    ∃ K ⊆ ball (0 : Space d) 1, IsCompact K ∧ hatSet (ball 0 1) φ Q ⊆ K := by
  sorry

/-- The archipelago of a regular realisation is contained in the ball. -/
theorem archipelago_subset (h : Admissible φ ν) (ξ : Measure (Space d)) :
    archipelago (ball 0 1) φ ξ ⊆ ball 0 1 := by
  sorry

/-- The set `Ω_𝒫 = 𝔹 \ A_𝒫` is open, for regular realisations. -/
theorem isOpen_diff_archipelago (h : Admissible φ ν) {ξ : Measure (Space d)}
    (hξ : IsRegularIn (ball 0 1) ξ) : IsOpen (ball 0 1 \ archipelago (ball 0 1) φ ξ) := by
  sorry

/-- The sets `Q̂` have bounded overlap with the Whitney cubes: at most `n` cubes `Qⱼ` have a set `Q̂ⱼ`
that meets `Q̂ₖ`. -/
theorem exists_encard_hatSet_le (h : Admissible φ ν) (hd : d ≠ 0) (hW : IsWhitney a ℓ) :
    ∃ n : ℕ, ∀ k, {j | (hatSet (ball 0 1) φ (cube (a j) (ℓ j)) ∩
      hatSet (ball 0 1) φ (cube (a k) (ℓ k))).Nonempty}.encard ≤ n := by
  sorry

end Admissible

end PD
