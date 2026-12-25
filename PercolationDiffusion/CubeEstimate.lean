/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.RandomCapacity

/-!
# The expected capacity of the obstacles in a cube

The two halves of the proof of Lemma 3, for a cube `Q` of side `s` and constants that bound the
variation of `φ` and `ν` near the cube. They are stated without the unit ball, so that they can be
used also in Section 5. Blueprint: `blueprint/M08_LemmaThree.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

universe u

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Space d)}
  {D Q K : Set (Space d)} {φ ν : Space d → ℝ}

/-- **The upper bound of Lemma 3**: `𝔼 [cap (A_𝒫 ∩ Q)] ≤ ∫_{Q̂} φ^(d-2) dμ`. -/
theorem lintegral_capacity_le (hd : 3 ≤ d) (hD : IsOpen D) (hφ : Measurable φ)
    (hφ0 : ∀ p ∈ D, 0 ≤ φ p) {Λ : Measure (Space d)} [SigmaFinite Λ]
    (hN : IsPoissonProcess P N Λ) (hΛ : ∀ K ⊆ D, IsCompact K → Λ K < ∞) (hQ : IsCompact Q)
    (hK : IsCompact K) (hKD : K ⊆ D) (hQK : hatSet D φ Q ⊆ K) :
    ∫⁻ ω, capacity (archipelago D φ (N ω) ∩ Q) ∂P ≤
      ∫⁻ p in hatSet D φ Q, ENNReal.ofReal (φ p ^ (d - 2)) ∂Λ := by
  sorry

/-- The deterministic part of the lower bound. The cube `Q` of side `s` is divided into `n^d` cubes
of side `s / n`, and `Q''` runs over the concentric cubes of side `s / (4n)`. If all the balls with
centres in `Q` have radius at least `ρ`, and `ρ` is small in comparison with `s` and `n`, then the
capacity of the obstacles in `Q` is at least `c ρ^(d-2)` times the number of the cubes `Q''` that
contain a point of the realisation. -/
theorem exists_mul_card_le_capacity (hd : 3 ≤ d) :
    ∃ c κ : ℝ≥0, 0 < c ∧ 0 < κ ∧ ∀ (D : Set (Space d)) (φ : Space d → ℝ) (ξ : Measure (Space d))
      (b : Space d) (s ρ : ℝ) (n : ℕ), 0 < s → 0 < ρ → 0 < n → cube b s ⊆ D →
      (∀ p ∈ cube b s, ρ ≤ φ p) → (n : ℝ) ^ d * ρ ^ (d - 2) ≤ κ * s ^ (d - 2) →
      ∀ J : Finset (Fin d → Fin n),
        (∀ j ∈ J, ∃ p ∈ cube (WithLp.toLp 2 fun i ↦ b i + s / n * ((j i : ℝ) + 3 / 8))
          (s / (4 * n)), ξ {p} ≠ 0) →
        c * ENNReal.ofReal (ρ ^ (d - 2)) * J.card ≤ capacity (archipelago D φ ξ ∩ cube b s) := by
  sorry

/-- **The lower bound of Lemma 3.** The constant `c` depends only on the dimension, on the bound `C`
for the variation of `ν` in the cube, on the bound `B` for `φ / s` and on the bound `M` for
`s² φ^(d-2) ν`. (Formally there is one constant for each universe of sample spaces.) -/
theorem exists_mul_le_lintegral_capacity (hd : 3 ≤ d) (B C M : ℝ) (hB : 0 < B) (hC : 0 < C)
    (hM : 0 < M) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (D : Set (Space d)) (φ ν : Space d → ℝ) (b : Space d) (s φ₀ ν₀ : ℝ),
      IsOpen D → Measurable φ → Measurable ν → (∀ K ⊆ D, IsCompact K → intensity D ν K < ∞) →
      0 < s → cube b s ⊆ D → 0 < φ₀ → 0 ≤ ν₀ → φ₀ ≤ B * s → s ^ 2 * φ₀ ^ (d - 2) * ν₀ ≤ M →
      (∀ p ∈ cube b s, φ₀ ≤ φ p) → (∀ p ∈ cube b s, ν₀ ≤ ν p) → (∀ p ∈ cube b s, ν p ≤ C * ν₀) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure (Space d)),
        IsPoissonProcess P N (intensity D ν) →
        c * ENNReal.ofReal (φ₀ ^ (d - 2)) * intensity D ν (cube b s) ≤
          ∫⁻ ω, capacity (archipelago D φ (N ω) ∩ cube b s) ∂P := by
  sorry

end PD
