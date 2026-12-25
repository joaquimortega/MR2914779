/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Admissible

/-!
# Lemma 3 and Proposition 1

The expected capacity of the obstacles in a Whitney cube, and the expected value of the Wiener-type
series, which is comparable with the Poisson balayage. The constants depend on the dimension and on
the constants in (5), (6) and (7) (in the paper: "only on dimension").
Blueprint: `blueprint/M08_LemmaThree.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

universe u

variable {d : ℕ} {φ ν : Space d → ℝ}

/-- **Lemma 3.** `𝔼 [cap (A_𝒫 ∩ Q)] ∼ φ(x)^(d-2) μ(Q)` for the Whitney cubes `Q` and the points
`x ∈ Q`. The constant does not depend on the Whitney decomposition nor on the process. -/
theorem lemma3 (hd : 3 ≤ d) (h : Admissible φ ν) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure (Space d)),
        IsPoissonProcess P N (intensity (ball 0 1) ν) → ∀ k, ∀ x ∈ cube (a k) (ℓ k),
          ∫⁻ ω, capacity (archipelago (ball 0 1) φ (N ω) ∩ cube (a k) (ℓ k)) ∂P ≤
              C * (ENNReal.ofReal (φ x ^ (d - 2)) * intensity (ball 0 1) ν (cube (a k) (ℓ k))) ∧
            ENNReal.ofReal (φ x ^ (d - 2)) * intensity (ball 0 1) ν (cube (a k) (ℓ k)) ≤
              C * ∫⁻ ω, capacity (archipelago (ball 0 1) φ (N ω) ∩ cube (a k) (ℓ k)) ∂P := by
  sorry

/-- The capacities `cap (A_𝒫 ∩ Qₖ)` are random variables. -/
theorem aemeasurable_capacity (h : Admissible φ ν) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Space d)}
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) {Q : Set (Space d)}
    (hQ : IsCompact Q) (hQb : Q ⊆ ball 0 1) :
    AEMeasurable (fun ω ↦ capacity (archipelago (ball 0 1) φ (N ω) ∩ Q)) P := by
  have := sigmaFinite_intensity (ball 0 1) ν
  obtain ⟨K, hKb, hK, hQK⟩ := h.exists_hatSet_subset hQb hQ
  refine ⟨fun ω ↦ capFunctional (ball 0 1) φ Q (N ω),
    (measurable_capFunctional measurableSet_ball h.measurable_radius hQ).comp hN.1, ?_⟩
  filter_upwards [hN.ae_isRegularIn isOpen_ball fun K hK hc ↦ h.intensity_lt_top hK hc] with ω hω
  exact (capFunctional_eq_capacity measurableSet_ball h.measurable_radius hQ hK hKb hQK hω).symm

/-- **Proposition 1.** `𝔼 [W(A_𝒫, τ)] ∼ ∫_𝔹 (1 - |x|²)² / |τ - x|^d φ(x)^(d-2) ν(x) dx`, with a
constant that does not depend on the point `τ` of the sphere. -/
theorem proposition1 (hd : 3 ≤ d) (h : Admissible φ ν) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure (Space d)),
        IsPoissonProcess P N (intensity (ball 0 1) ν) → ∀ τ : sphere (0 : Space d) 1,
          ∫⁻ ω, wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ∂P ≤ C * balayage φ ν τ ∧
            balayage φ ν τ ≤ C * ∫⁻ ω, wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ∂P := by
  sorry

end PD
