/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Capacity
public import PercolationDiffusion.Poisson

/-!
# The capacity of a random archipelago

The capacity `cap (A_𝒫 ∩ Q)` for a compact set `Q` is a random variable: it is almost surely equal
to `capFunctional D φ Q`, a measurable function of the realisation, which depends only on the points
of the process in the set `hatSet D φ Q` of the possible centres of the balls that meet `Q` (the set
`Q̂` in the proof of Lemma 2). The paper does not discuss measurability.
Blueprint: `blueprint/M07_RandomCapacity.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {D Q E : Set (Space d)} {φ : Space d → ℝ} {ξ : Measure (Space d)}

/-- The set `Q̂` of the centres `p` in `D` of balls `B̄(p, φ(p))` that meet `Q`. -/
def hatSet (D : Set (Space d)) (φ : Space d → ℝ) (Q : Set (Space d)) : Set (Space d) :=
  {p ∈ D | (closedBall p (φ p) ∩ Q).Nonempty}

/-- `Q̂` is measurable for compact `Q`. -/
theorem measurableSet_hatSet (hD : MeasurableSet D) (hφ : Measurable φ) (hQ : IsCompact Q) :
    MeasurableSet (hatSet D φ Q) := by
  sorry

/-- A countable family of open sets that computes the capacity of all compact sets. -/
def capacityBasis (d : ℕ) : ℕ → Set (Space d) :=
  (exists_countable_isOpen_capacity d).choose

/-- The capacity of `A_𝒫 ∩ Q` as a function of the realisation: the infimum of the capacities of
the sets `U` of a countable family of open sets, such that no ball with centre at a point of the
realisation meets `Q \ U`. -/
def capFunctional (D : Set (Space d)) (φ : Space d → ℝ) (Q : Set (Space d))
    (ξ : Measure (Space d)) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : ξ (hatSet D φ (Q \ capacityBasis d n)) = 0), capacity (capacityBasis d n)

/-- `capFunctional` is measurable. -/
theorem measurable_capFunctional (hD : MeasurableSet D) (hφ : Measurable φ) (hQ : IsCompact Q) :
    Measurable (capFunctional D φ Q) := by
  sorry

/-- `capFunctional` depends only on the restriction of the realisation to `Q̂`. -/
theorem capFunctional_restrict_hatSet (hD : MeasurableSet D) (hφ : Measurable φ)
    (hQ : IsCompact Q) (ξ : Measure (Space d)) :
    capFunctional D φ Q (ξ.restrict (hatSet D φ Q)) = capFunctional D φ Q ξ := by
  sorry

/-- For regular realisations `capFunctional` is the capacity of `A_𝒫 ∩ Q`. The centres of the balls
that meet `Q` are assumed to lie in a compact subset `K` of `D`. -/
theorem capFunctional_eq_capacity (hD : MeasurableSet D) (hφ : Measurable φ) (hQ : IsCompact Q)
    {K : Set (Space d)} (hK : IsCompact K) (hKD : K ⊆ D) (hQK : hatSet D φ Q ⊆ K)
    (hξ : IsRegularIn D ξ) :
    capFunctional D φ Q ξ = capacity (archipelago D φ ξ ∩ Q) := by
  sorry

/-- The number of balls does not matter for the upper bound: `cap (A_𝒫 ∩ Q)` is at most the sum of
`φ(p)^(d-2)` over the points `p` in `Q̂`. -/
theorem capacity_archipelago_inter_le (hd : 3 ≤ d) (hD : MeasurableSet D) (hφ : Measurable φ)
    (hφ0 : ∀ p ∈ D, 0 ≤ φ p) (hQ : IsCompact Q) {K : Set (Space d)} (hK : IsCompact K)
    (hKD : K ⊆ D) (hQK : hatSet D φ Q ⊆ K) (hξ : IsRegularIn D ξ) :
    capacity (archipelago D φ ξ ∩ Q) ≤
      ∫⁻ p in hatSet D φ Q, ENNReal.ofReal (φ p ^ (d - 2)) ∂ξ := by
  sorry

end PD
