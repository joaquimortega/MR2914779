/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Green
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Superharmonic functions are limits of Green potentials

A continuous superharmonic function `v` on the unit ball with `0 ≤ v ≤ 1` is a locally uniform
limit of Green potentials of smooth densities `fₙ ≥ 0` with compact support in the ball. This
replaces the Riesz decomposition theorem. The idea: `min(v + ε, K (|x|^(2-d) - 1))` is equal to
`v + ε` on a large ball, extends to a superharmonic function in the whole space and vanishes on the
sphere; its mollifications are Green potentials. Blueprint: `blueprint/M04_Green.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology ContDiff

namespace PD

variable {d : ℕ} {v w : Space d → ℝ} {r ε : ℝ}

/-- The truncated function: `v + ε` where it is below `K (|x|^(2-d) - 1)`, for large `K`. It is
superharmonic in the whole space, equal to `v + ε` on `closedBall 0 r`, and equal to a multiple of
`|x|^(2-d) - 1` outside a compact subset of the ball. -/
theorem exists_superharmonicOn_univ (hd : 3 ≤ d) (hv : SuperharmonicOn v (ball 0 1))
    (h0 : ∀ x ∈ ball (0 : Space d) 1, 0 ≤ v x) (h1 : ∀ x ∈ ball (0 : Space d) 1, v x ≤ 1)
    (hr0 : 0 < r) (hr : r < 1) (hε : 0 < ε) :
    ∃ (w : Space d → ℝ) (K s : ℝ), SuperharmonicOn w univ ∧ 0 < K ∧ r < s ∧ s < 1 ∧
      (∀ x ∈ closedBall (0 : Space d) r, w x = v x + ε) ∧
      ∀ x, s ≤ ‖x‖ → w x = K * ((‖x‖ ^ (d - 2))⁻¹ - 1) := by
  sorry

/-- Mollification: a superharmonic function in the whole space is a locally uniform limit of smooth
functions with nonpositive Laplacian, which are equal to it far from the points where it is not
harmonic. -/
theorem exists_mollification (hd : 3 ≤ d) (hw : SuperharmonicOn w univ) {K s : ℝ} (hs0 : 0 < s)
    (hs : s < 1) (hK : ∀ x, s ≤ ‖x‖ → w x = K * ((‖x‖ ^ (d - 2))⁻¹ - 1)) (hε : 0 < ε) :
    ∃ (g : Space d → ℝ) (t : ℝ), ContDiff ℝ ∞ g ∧ (∀ x, Δ g x ≤ 0) ∧ s ≤ t ∧ t < 1 ∧
      (∀ x, t ≤ ‖x‖ → g x = K * ((‖x‖ ^ (d - 2))⁻¹ - 1)) ∧
      ∀ x ∈ closedBall (0 : Space d) 1, |g x - w x| ≤ ε := by
  sorry

/-- A smooth function that is a multiple of `|x|^(2-d) - 1` near and outside the sphere is the
Green potential of minus its Laplacian. -/
theorem eq_greenPotential (hd : 3 ≤ d) {g : Space d → ℝ} (hg : ContDiff ℝ ∞ g) {K t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (hK : ∀ x, t ≤ ‖x‖ → g x = K * ((‖x‖ ^ (d - 2))⁻¹ - 1)) :
    tsupport (Δ g) ⊆ closedBall 0 t ∧
      ∀ x ∈ closedBall (0 : Space d) 1, g x = ∫ y, ballGreenKernel d x y * -Δ g y := by
  sorry

/-- **A superharmonic function with values in `[0, 1]` is a locally uniform limit of Green
potentials** of smooth nonnegative densities with compact support in the ball. -/
theorem SuperharmonicOn.exists_tendsto_greenPotential (hd : 3 ≤ d)
    (hv : SuperharmonicOn v (ball 0 1)) (h0 : ∀ x ∈ ball (0 : Space d) 1, 0 ≤ v x)
    (h1 : ∀ x ∈ ball (0 : Space d) 1, v x ≤ 1) :
    ∃ f : ℕ → Space d → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧ (∀ n y, 0 ≤ f n y) ∧
      (∀ n, tsupport (f n) ⊆ ball 0 1) ∧
      ∀ r < 1, TendstoUniformlyOn (fun n x ↦ ∫ y, ballGreenKernel d x y * f n y) v atTop
        (closedBall 0 r) := by
  sorry

end PD
