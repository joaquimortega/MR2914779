/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.RandomSeries
public import PercolationDiffusion.SpaceWiener

/-!
# Percolation diffusion in space

Section 5 of the paper: the estimates (22) and (23) and the criterion for percolation diffusion in
`ℝᵈ`. Blueprint: `blueprint/M11_Space.md`, Part B.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

universe u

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

/-- **(22)**: `𝔼 [cap (A_𝒫 ∩ Qₖ)] ∼ φ(x)^(d-2) μ(Qₖ)` for `x ∈ Qₖ`. -/
theorem AdmissibleInSpace.lintegral_capacity (hd : 3 ≤ d) (h : AdmissibleInSpace φ ν) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      (N : Ω → Measure (Space d)), IsPoissonProcess P N (intensity univ ν) →
        ∀ q, ∀ x ∈ cube (spaceCorner q) (3 ^ q.1),
          ∫⁻ ω, capacity (archipelago univ φ (N ω) ∩ cube (spaceCorner q) (3 ^ q.1)) ∂P ≤
              C * (ENNReal.ofReal (φ x ^ (d - 2)) *
                intensity univ ν (cube (spaceCorner q) (3 ^ q.1))) ∧
            ENNReal.ofReal (φ x ^ (d - 2)) * intensity univ ν (cube (spaceCorner q) (3 ^ q.1)) ≤
              C * ∫⁻ ω, capacity (archipelago univ φ (N ω) ∩ cube (spaceCorner q) (3 ^ q.1))
                ∂P := by
  sorry

/-- **(23)**: `𝔼 [W(A_𝒫, ∞)] ∼ ∫_{ℝᵈ \ 𝔹} (φ(x) / |x|)^(d-2) ν(x) dx`. -/
theorem AdmissibleInSpace.lintegral_wienerSeries (hd : 3 ≤ d) (h : AdmissibleInSpace φ ν) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      (N : Ω → Measure (Space d)), IsPoissonProcess P N (intensity univ ν) →
        ∫⁻ ω, wienerSeriesAtInfinity (archipelago univ φ (N ω)) ∂P ≤
            C * ∫⁻ x in (ball 0 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ (d - 2) * ν x) ∧
          ∫⁻ x in (ball 0 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ (d - 2) * ν x) ≤
            C * ∫⁻ ω, wienerSeriesAtInfinity (archipelago univ φ (N ω)) ∂P := by
  sorry

/-- **The criterion of Section 5.** Percolation diffusion occurs in space if and only if the
integral in (23) is finite, and then the archipelago is avoidable with probability `1`. -/
theorem percolation_in_space (hd : 3 ≤ d) (h : AdmissibleInSpace φ ν) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Space d)}
    (hN : IsPoissonProcess P N (intensity univ ν)) :
    (P {ω | AvoidableInSpace (archipelago univ φ (N ω))} ≠ 0 ↔
        ∫⁻ x in (ball (0 : Space d) 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ (d - 2) * ν x) ≠ ∞) ∧
      (P {ω | AvoidableInSpace (archipelago univ φ (N ω))} ≠ 0 →
        ∀ᵐ ω ∂P, AvoidableInSpace (archipelago univ φ (N ω))) := by
  sorry

/-- The last remark of the paper: for `ν` constant and `φ` radial the criterion is
`∫₁^∞ r φ(r)^(d-2) dr < ∞`. -/
theorem percolation_in_space_radial (hd : 3 ≤ d) {φ₀ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : AdmissibleInSpace (fun x : Space d ↦ φ₀ ‖x‖) fun _ ↦ c) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Space d)}
    (hN : IsPoissonProcess P N (intensity univ fun _ ↦ c)) :
    P {ω | AvoidableInSpace (archipelago univ (fun x ↦ φ₀ ‖x‖) (N ω))} ≠ 0 ↔
      ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r * φ₀ r ^ (d - 2)) ≠ ∞ := by
  sorry

end PD
