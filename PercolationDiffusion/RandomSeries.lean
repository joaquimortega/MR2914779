/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.PropositionOne

/-!
# Lemma 2 and Lemma 4: the series `W(A_𝒫, τ)` as a random variable

The cubes are divided into finitely many groups, such that the sets `Q̂` of the cubes of one group
are disjoint. The terms of the series that belong to one group are independent and uniformly
bounded; the zero-one law of Kolmogorov gives Lemma 2, and the three-series theorem gives Lemma 4.
Blueprint: `blueprint/M09_RandomSeries.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Space d)}
  {φ ν : Space d → ℝ} {a : ℕ → Space d} {ℓ : ℕ → ℝ}

/-- Greedy colouring: if every `k` is related to at most `n` indices, the indices can be divided
into `n + 1` groups such that different related indices are in different groups. -/
theorem exists_colouring {r : ℕ → ℕ → Prop} (hsymm : ∀ j k, r j k → r k j) {n : ℕ}
    (hn : ∀ k, {j | r j k}.encard ≤ n) :
    ∃ g : ℕ → Fin (n + 1), ∀ j k, j ≠ k → r j k → g j ≠ g k := by
  sorry

/-- A series of independent random variables with values in `[0, ∞]` is finite with probability `0`
or `1`, if its terms are finite. -/
theorem measure_tsum_ne_top_eq_zero_or_one {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) (hfin : ∀ k ω, X k ω ≠ ∞) :
    P {ω | ∑' k, X k ω ≠ ∞} = 0 ∨ P {ω | ∑' k, X k ω ≠ ∞} = 1 := by
  sorry

/-- A series of independent, uniformly bounded, nonnegative random variables that is finite almost
surely has finite expectation. This is the consequence of the three-series theorem that the proof of
Lemma 4 uses. -/
theorem tsum_lintegral_ne_top_of_ae {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) {B : ℝ≥0} (hB : ∀ k ω, X k ω ≤ B)
    (h : ∀ᵐ ω ∂P, ∑' k, X k ω ≠ ∞) : ∑' k, ∫⁻ ω, X k ω ∂P ≠ ∞ := by
  sorry

/-- The terms of the Wiener-type series are uniformly bounded. -/
theorem exists_term_le (hd : 3 ≤ d) :
    ∃ B : ℝ≥0, ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ (A : Set (Space d)) (τ : sphere (0 : Space d) 1) (k : ℕ),
        ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) *
          capacity (A ∩ cube (a k) (ℓ k)) ≤ B := by
  sorry

/-- The decomposition of the series into finitely many series of independent random variables; the
random variables are independent of the point `τ`, which enters only in the coefficients. -/
theorem exists_independent_groups (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) (hW : IsWhitney a ℓ) :
    ∃ (n : ℕ) (g : ℕ → Fin (n + 1)) (Y : ℕ → Ω → ℝ≥0∞), (∀ k, Measurable (Y k)) ∧
      (∀ᵐ ω ∂P, ∀ k, Y k ω = capacity (archipelago (ball 0 1) φ (N ω) ∩ cube (a k) (ℓ k))) ∧
      (∀ k ω, Y k ω ≤ capacity (cube (a k) (ℓ k))) ∧
      ∀ i, iIndepFun (fun k : {k // g k = i} ↦ Y k) P := by
  sorry

/-- **Lemma 2**, in terms of the series (13): the event `W(A_𝒫, τ) < ∞` has probability `0` or
`1`. -/
theorem lemma2 (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) (hW : IsWhitney a ℓ)
    (τ : sphere (0 : Space d) 1) :
    P {ω | wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ≠ ∞} = 0 ∨
      P {ω | wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ≠ ∞} = 1 := by
  sorry

/-- **Lemma 4.** The expected value of `W(A_𝒫, τ)` is finite if and only if the series is
convergent for almost all realisations. -/
theorem lemma4 (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) (hW : IsWhitney a ℓ)
    (τ : sphere (0 : Space d) 1) :
    ∫⁻ ω, wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ∂P ≠ ∞ ↔
      ∀ᵐ ω ∂P, wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ≠ ∞ := by
  sorry

end PD
