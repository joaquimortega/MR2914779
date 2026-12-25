/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.LemmaOne

/-!
# The Wiener criterion at infinity

A closed subset `A` of `ℝᵈ` is avoidable if and only if the series (21) is finite. The paper quotes
this from the literature. Blueprint: `blueprint/M11_Space.md`, Part A.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {A : Set (Space d)}

/-- An avoidable closed set carries a superharmonic function on `ℝᵈ` with values in `[0, 1]`, equal
to `1` on the set, and with infimum `0`. -/
theorem AvoidableInSpace.exists_superharmonicOn (hd : d ≠ 0) (hA : IsClosed A)
    (h : AvoidableInSpace A) :
    ∃ v : Space d → ℝ, SuperharmonicOn v univ ∧ (∀ x, 0 ≤ v x) ∧ (∀ x, v x ≤ 1) ∧
      (∀ x ∈ A, v x = 1) ∧ ∀ ε > (0 : ℝ), ∃ x, v x < ε := by
  sorry

/-- A nonnegative superharmonic function with infimum `0` is small at some point of every large
shell. -/
theorem SuperharmonicOn.exists_shell_lt (hd : d ≠ 0) {v : Space d → ℝ}
    (hv : SuperharmonicOn v univ) (h0 : ∀ x, 0 ≤ v x) (hinf : ∀ ε > (0 : ℝ), ∃ x, v x < ε) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ x : Space d, R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R ∧ v x < ε := by
  sorry

/-- The Newtonian potential of a smooth nonnegative density with compact support is a continuous
superharmonic function on `ℝᵈ` that tends to `0` at infinity. -/
theorem newtonianPotential_properties (hd : 3 ≤ d) {g : Space d → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : ∀ y, 0 ≤ g y) (hc : HasCompactSupport g) :
    SuperharmonicOn (fun x ↦ ∫ y, newtonianKernel d (x - y) * g y) univ ∧
      (∀ x, 0 ≤ ∫ y, newtonianKernel d (x - y) * g y) ∧
      Tendsto (fun x ↦ ∫ y, newtonianKernel d (x - y) * g y) (Bornology.cobounded (Space d))
        (𝓝 0) := by
  sorry

/-- The first half of the criterion. -/
theorem avoidableInSpace_of_wienerSeries (hd : 3 ≤ d) (hA : IsClosed A)
    (h : wienerSeriesAtInfinity A ≠ ∞) : AvoidableInSpace A := by
  sorry

/-- The second half of the criterion. -/
theorem AvoidableInSpace.wienerSeries_ne_top (hd : 3 ≤ d) (hA : IsClosed A)
    (h : AvoidableInSpace A) : wienerSeriesAtInfinity A ≠ ∞ := by
  sorry

/-- **The Wiener criterion at infinity**: a closed subset `A` of `ℝᵈ` is avoidable if and only if
the series (21) is finite. -/
theorem avoidableInSpace_iff (hd : 3 ≤ d) (hA : IsClosed A) :
    AvoidableInSpace A ↔ wienerSeriesAtInfinity A ≠ ∞ :=
  ⟨AvoidableInSpace.wienerSeries_ne_top hd hA, avoidableInSpace_of_wienerSeries hd hA⟩

end PD
