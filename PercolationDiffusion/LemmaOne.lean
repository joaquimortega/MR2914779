/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.GreenApprox
public import PercolationDiffusion.LemmaOneIf
public import PercolationDiffusion.LimitMeasure

/-!
# Lemma 1: avoidable sets and the Wiener-type series

`A` is avoidable if and only if `W(A, τ) < ∞` for the points `τ` of a set of positive measure of the
sphere. Blueprint: `blueprint/M05_LemmaOne.md`, Step 5.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {A : Set (Space d)} {a : ℕ → Space d} {ℓ : ℕ → ℝ}

/-- The cut-off of a cube: `1` at distance at most `ℓ / 4`, and `0` at distance at least `ℓ / 2`. -/
def cubeCutoff (a : Space d) (ℓ : ℝ) (y : Space d) : ℝ :=
  max 0 (min 1 (2 - 4 * infDist y (cube a ℓ) / ℓ))

/-- The integral over a subset `T` of the sphere of `ρₖ(τ)^(-d)` is at most
`C / dist(T, Qₖ)`. -/
theorem exists_lintegral_infDist_pow_le (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ (T : Set (sphere (0 : Space d) 1)) (k : ℕ) (s : ℝ), MeasurableSet T → 0 < s →
        (∀ τ ∈ T, s ≤ infDist (τ : Space d) (cube (a k) (ℓ k))) →
        ∫⁻ τ in T, ENNReal.ofReal ((infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d)⁻¹)
          ∂volume.toSphere ≤ C * ENNReal.ofReal s⁻¹ := by
  sorry

/-- The integral of Marcinkiewicz: the sum of `ℓₖ^d / dist(T, Qₖ)` over the cubes far from the
closed set `T` of the sphere, in comparison with their size, is finite. -/
theorem tsum_far_cubes_lt_top (hd : 3 ≤ d) (hW : IsWhitney a ℓ) {T : Set (Space d)}
    (hT : IsClosed T) (hTs : T ⊆ sphere 0 1) (hne : T.Nonempty) :
    ∑' k : {k | ∀ τ ∈ T, 20 * √d * ℓ k ≤ infDist τ (cube (a k) (ℓ k))},
      ENNReal.ofReal (ℓ k ^ d / infDist (a k) T) < ∞ := by
  sorry

/-- **Lemma 1, second half.** The Wiener-type series of an avoidable set is finite on a set of
positive measure of the sphere. -/
theorem Avoidable.wienerSeries_lt_top (hd : 3 ≤ d) (hW : IsWhitney a ℓ) (hA : A ⊆ ball 0 1)
    (hcl : IsOpen (ball 0 1 \ A)) (h : Avoidable A) :
    (volume : Measure (Space d)).toSphere {τ | wienerSeries a ℓ A τ ≠ ∞} ≠ 0 := by
  sorry

/-- **Lemma 1.** A relatively closed subset `A` of the unit ball is avoidable if and only if
`W(A, τ) < ∞` for a set of points `τ` of positive measure on the sphere. -/
theorem lemma1 (hd : 3 ≤ d) (hW : IsWhitney a ℓ) (hA : A ⊆ ball 0 1)
    (hcl : IsOpen (ball 0 1 \ A)) :
    Avoidable A ↔ (volume : Measure (Space d)).toSphere {τ | wienerSeries a ℓ A τ ≠ ∞} ≠ 0 :=
  ⟨Avoidable.wienerSeries_lt_top hd hW hA hcl, avoidable_of_wienerSeries_lt_top hd hW hA hcl⟩

end PD
