/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.LemmaOne
public import PercolationDiffusion.RandomSeries

/-!
# Theorem 1 and Corollary 1

Percolation diffusion occurs if and only if the Poisson balayage (9) is finite on a set of positive
measure of the sphere, and then the archipelago is avoidable with probability `1`. In the radial
case the condition is the integral (10); Lundh's case is (11). The last theorem is the remark
on (12).
Blueprint: `blueprint/M10_TheoremOne.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Space d)}
  {φ ν : Space d → ℝ}

/-- The balayage is a measurable function on the sphere. -/
theorem measurable_balayage (h : Admissible φ ν) : Measurable (balayage φ ν) := by
  sorry

/-- The first half of Theorem 1: if the balayage is finite on a set of positive measure of the
sphere, the archipelago is avoidable with probability `1`. -/
theorem ae_avoidable_of_balayage (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν))
    (hb : (volume : Measure (Space d)).toSphere {τ | balayage φ ν τ ≠ ∞} ≠ 0) :
    ∀ᵐ ω ∂P, Avoidable (archipelago (ball 0 1) φ (N ω)) := by
  sorry

/-- The second half of Theorem 1: percolation diffusion implies that the balayage is finite on a set
of positive measure. -/
theorem PercolationDiffusion.balayage_ne_top (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) (hp : PercolationDiffusion P N φ) :
    (volume : Measure (Space d)).toSphere {τ | balayage φ ν τ ≠ ∞} ≠ 0 := by
  sorry

/-- **Theorem 1.** Suppose that (5), (6) and (7) hold. Percolation diffusion occurs if and only if
the balayage (9) is finite for a set of points `τ` of positive measure on the sphere. Furthermore,
in the case of percolation diffusion the random archipelago is avoidable with probability `1`. -/
theorem theorem1 (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) :
    (PercolationDiffusion P N φ ↔
        (volume : Measure (Space d)).toSphere {τ | balayage φ ν τ ≠ ∞} ≠ 0) ∧
      (PercolationDiffusion P N φ → ∀ᵐ ω ∂P, Avoidable (archipelago (ball 0 1) φ (N ω))) := by
  have := hN.isProbabilityMeasure
  refine ⟨⟨fun hp ↦ hp.balayage_ne_top hd h hN, fun hb ↦ ?_⟩,
    fun hp ↦ ae_avoidable_of_balayage hd h hN (hp.balayage_ne_top hd h hN)⟩
  have h1 := ae_avoidable_of_balayage hd h hN hb
  intro h0
  have h2 : ∀ᵐ _ ∂P, False := by
    filter_upwards [h1, measure_eq_zero_iff_ae_notMem.1 h0] with ω ha hb using hb ha
  simp [IsProbabilityMeasure.ne_zero] at h2

/-- The second formulation of Theorem 1: percolation diffusion occurs if and only if the balayage is
*bounded* on a set of positive measure. -/
theorem theorem1_bounded (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) :
    PercolationDiffusion P N φ ↔
      ∃ (T : Set (sphere (0 : Space d) 1)) (M : ℝ≥0), MeasurableSet T ∧
        (volume : Measure (Space d)).toSphere T ≠ 0 ∧ ∀ τ ∈ T, balayage φ ν τ ≤ M := by
  sorry

/-- For radial functions the balayage is comparable with the integral (10). -/
theorem balayage_radial_ne_top_iff (hd : 3 ≤ d) {φ₀ ν₀ : ℝ → ℝ}
    (h : Admissible (fun x : Space d ↦ φ₀ ‖x‖) fun x ↦ ν₀ ‖x‖) (τ : sphere (0 : Space d) 1) :
    balayage (fun x : Space d ↦ φ₀ ‖x‖) (fun x ↦ ν₀ ‖x‖) τ ≠ ∞ ↔
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) * φ₀ t ^ (d - 2) * ν₀ t) ≠ ∞ := by
  sorry

/-- **Corollary 1.** If `φ` and `ν` are radial, percolation diffusion occurs if and only if
`∫₀¹ (1 - t) φ(t)^(d-2) ν(t) dt < ∞`. -/
theorem corollary1 (hd : 3 ≤ d) {φ₀ ν₀ : ℝ → ℝ}
    (h : Admissible (fun x : Space d ↦ φ₀ ‖x‖) fun x ↦ ν₀ ‖x‖)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) fun x ↦ ν₀ ‖x‖)) :
    PercolationDiffusion P N (fun x ↦ φ₀ ‖x‖) ↔
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) * φ₀ t ^ (d - 2) * ν₀ t) ≠ ∞ := by
  rw [(theorem1 hd h hN).1]
  have hb := balayage_radial_ne_top_iff hd h
  simp only [hb]
  by_cases hI : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) * φ₀ t ^ (d - 2) * ν₀ t) = ∞
  · simp [hI]
  · have : NeZero d := ⟨by omega⟩
    have : Nontrivial (Space d) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    simp [hI, NeZero.ne, (measure_ball_pos volume (0 : Space d) one_pos).ne']

/-- **Lundh's theorem**, the case `φ(t) = c (1 - t)` of Corollary 1: the condition is (11). -/
theorem corollary1_lundh (hd : 3 ≤ d) {c : ℝ} {ν₀ : ℝ → ℝ}
    (h : Admissible (fun x : Space d ↦ c * (1 - ‖x‖)) fun x ↦ ν₀ ‖x‖)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) fun x ↦ ν₀ ‖x‖)) :
    PercolationDiffusion P N (fun x ↦ c * (1 - ‖x‖)) ↔
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ (d - 1) * ν₀ t) ≠ ∞ := by
  sorry

/-- **The remark on (12).** For `φ(t) = c (1 - t)` and `ν(t) = (1 - t)^(1-d)` there is percolation
diffusion, with probability `1`, although the expected number of obstacles is infinite; in fact
almost surely there are infinitely many obstacles. -/
theorem percolation_with_infinitely_many_obstacles (hd : 3 ≤ d) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) fun x ↦ ((1 - ‖x‖) ^ (d - 1))⁻¹)) :
    PercolationDiffusion P N (fun x ↦ c * (1 - ‖x‖)) ∧
      (∀ᵐ ω ∂P, Avoidable (archipelago (ball 0 1) (fun x ↦ c * (1 - ‖x‖)) (N ω))) ∧
      ∫⁻ ω, N ω (ball 0 1) ∂P = ∞ ∧ ∀ᵐ ω ∂P, N ω (ball 0 1) = ∞ := by
  sorry

end PD
