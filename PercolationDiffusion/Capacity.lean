/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Defs

/-!
# Newtonian capacity

Potentials and the capacity of `Defs.lean`. The uniform probability measure on the sphere of centre
`a` and radius `r` has potential `max(|x - a|, r)^(2-d)`; hence balls have capacity `r^(d-2)`, and a
measure with potential at most `C` gives mass at most `C cap E` to `E`. The last section is the
superadditivity property (18) of Aikawa and Borichev. Blueprint: `blueprint/M02_Capacity.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology Pointwise

namespace PD

variable {d : ℕ} {E F : Set (Space d)} {μ ν : Measure (Space d)} {a x : Space d} {r : ℝ}

/-! ### Potentials -/

/-- The kernel `(x, y) ↦ |x - y|^(2-d)` is measurable. -/
theorem measurable_kernel :
    Measurable fun p : Space d × Space d ↦ (edist p.1 p.2 ^ (d - 2))⁻¹ := by
  sorry

/-- The potential of an s-finite measure is measurable. -/
theorem measurable_potential [SFinite μ] : Measurable (potential μ) := by
  sorry

/-- The potential of an arbitrary measure is lower semicontinuous. -/
theorem lowerSemicontinuous_potential (μ : Measure (Space d)) :
    LowerSemicontinuous (potential μ) := by
  sorry

/-- Potentials are additive in the measure. -/
theorem potential_add (μ ν : Measure (Space d)) (x : Space d) :
    potential (μ + ν) x = potential μ x + potential ν x := by
  sorry

/-- Potentials are homogeneous in the measure. -/
theorem potential_smul (c : ℝ≥0∞) (μ : Measure (Space d)) (x : Space d) :
    potential (c • μ) x = c * potential μ x := by
  sorry

/-- Potentials are countably additive in the measure. -/
theorem potential_sum {ι : Type*} (m : ι → Measure (Space d)) (x : Space d) :
    potential (Measure.sum m) x = ∑' i, potential (m i) x := by
  sorry

/-- Potentials are monotone in the measure. -/
theorem potential_mono (h : μ ≤ ν) (x : Space d) : potential μ x ≤ potential ν x := by
  sorry

/-- The symmetry of the mutual energy of two measures. -/
theorem lintegral_potential_comm [SFinite μ] [SFinite ν] :
    ∫⁻ x, potential μ x ∂ν = ∫⁻ x, potential ν x ∂μ := by
  sorry

/-! ### The uniform measure on a sphere -/

/-- The uniform probability measure on the sphere of centre `a` and radius `r`. -/
def sphereMeasure (a : Space d) (r : ℝ) : Measure (Space d) :=
  ((volume : Measure (Space d)).toSphere univ)⁻¹ •
    (volume : Measure (Space d)).toSphere.map
      fun θ : sphere (0 : Space d) 1 ↦ a + r • (θ : Space d)

/-- `sphereMeasure a r` is a probability measure. -/
theorem isProbabilityMeasure_sphereMeasure (hd : 3 ≤ d) (a : Space d) (r : ℝ) :
    IsProbabilityMeasure (sphereMeasure a r) := by
  sorry

/-- `sphereMeasure a r` is carried by the sphere. -/
theorem sphereMeasure_compl_sphere (hr : 0 ≤ r) (a : Space d) :
    sphereMeasure a r (sphere a r)ᶜ = 0 := by
  sorry

/-- **Newton's theorem.** The potential of the uniform measure on a sphere is
`max(|x - a|, r)^(2-d)`. -/
theorem potential_sphereMeasure (hd : 3 ≤ d) (hr : 0 < r) (a x : Space d) :
    potential (sphereMeasure a r) x = ENNReal.ofReal ((max (dist x a) r ^ (d - 2))⁻¹) := by
  sorry

/-- The potential of Lebesgue measure on a ball, at a point outside: the mass can be moved to the
centre. -/
theorem potential_restrict_ball_of_le_dist (hd : 3 ≤ d) (hr : 0 < r) (hx : r ≤ dist x a) :
    potential (volume.restrict (ball a r)) x =
      volume (ball a r) * ENNReal.ofReal ((dist x a ^ (d - 2))⁻¹) := by
  sorry

/-- The potential of Lebesgue measure on a ball is bounded. -/
theorem exists_potential_restrict_ball_le (hd : 3 ≤ d) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ a x : Space d, potential (volume.restrict (ball a R)) x ≤ C := by
  sorry

/-! ### Capacity -/

/-- A measure with potential at least `1` on `E` bounds the capacity of `E`. -/
theorem capacity_le (h : ∀ x ∈ E, 1 ≤ potential μ x) : capacity E ≤ μ univ := by
  sorry

/-- A measure with potential at least `t` on `E` bounds the capacity of `E`. -/
theorem mul_capacity_le {t : ℝ≥0∞} (h : ∀ x ∈ E, t ≤ potential μ x) :
    t * capacity E ≤ μ univ := by
  sorry

/-- Capacity is monotone. -/
@[gcongr]
theorem capacity_mono (h : E ⊆ F) : capacity E ≤ capacity F := by
  sorry

/-- The empty set has capacity `0`. -/
@[simp]
theorem capacity_empty : capacity (∅ : Set (Space d)) = 0 := by
  sorry

/-- Capacity is countably subadditive. -/
theorem capacity_iUnion_le {ι : Type*} [Countable ι] (E : ι → Set (Space d)) :
    capacity (⋃ i, E i) ≤ ∑' i, capacity (E i) := by
  sorry

/-- If the potential of `ν` is at most `C` everywhere, then `ν E ≤ C cap E`. -/
theorem measure_le_mul_capacity (hd : 3 ≤ d) [SFinite ν] {C : ℝ≥0} (h : ∀ x, potential ν x ≤ C)
    (E : Set (Space d)) : ν E ≤ C * capacity E := by
  sorry

/-- **The capacity of a closed ball** of radius `r` is `r^(d-2)`. -/
theorem capacity_closedBall (hd : 3 ≤ d) (hr : 0 ≤ r) (a : Space d) :
    capacity (closedBall a r) = ENNReal.ofReal (r ^ (d - 2)) := by
  sorry

/-- The scaling law for capacity, `cap (αE) = α^(d-2) cap E`. -/
theorem capacity_smul (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) (E : Set (Space d)) :
    capacity (α • E) = ENNReal.ofReal (α ^ (d - 2)) * capacity E := by
  sorry

/-- The capacity of a bounded set is finite. -/
theorem capacity_lt_top (hd : 3 ≤ d) (hE : Bornology.IsBounded E) : capacity E < ∞ := by
  sorry

/-- Capacity is outer regular. -/
theorem exists_isOpen_capacity_lt {t : ℝ≥0∞} (h : capacity E < t) :
    ∃ U, IsOpen U ∧ E ⊆ U ∧ capacity U < t := by
  sorry

/-- There is one countable family of open sets that computes the capacity of all compact sets. -/
theorem exists_countable_isOpen_capacity (d : ℕ) :
    ∃ 𝒰 : ℕ → Set (Space d), (∀ n, IsOpen (𝒰 n)) ∧
      ∀ K, IsCompact K → ∀ t, capacity K < t → ∃ n, K ⊆ 𝒰 n ∧ capacity (𝒰 n) < t := by
  sorry

/-! ### Superadditivity: the property (18) of Aikawa and Borichev -/

/-- **(18), Aikawa and Borichev.** Let the balls `B(yᵢ, ρᵢ)` lie in a ball of radius `1`, let
`ρᵢ ≤ 1 / √(σ_d 2^d)`, where `σ_d` is the volume of the unit ball, and let the larger balls
`B(yᵢ, σ_d^(-1/d) ρᵢ^(1-2/d))` be disjoint. Then `cap (⋃ B(yᵢ, ρᵢ)) ≥ c ∑ ρᵢ^(d-2)`, where `c`
depends only on `d`. -/
theorem exists_mul_tsum_le_capacity_iUnion_ball (hd : 3 ≤ d) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (y : ℕ → Space d) (ρ : ℕ → ℝ) (I : Set ℕ) (z : Space d),
      (∀ i ∈ I, 0 < ρ i) → (∀ i ∈ I, ball (y i) (ρ i) ⊆ ball z 1) →
      (∀ i ∈ I, ρ i ≤ 1 / √(volume.real (ball (0 : Space d) 1) * 2 ^ d)) →
      I.PairwiseDisjoint (fun i ↦ ball (y i)
        (volume.real (ball (0 : Space d) 1) ^ (-(1 / d : ℝ)) * ρ i ^ (1 - 2 / d : ℝ))) →
      c * ∑' i : I, capacity (ball (y i) (ρ i)) ≤ capacity (⋃ i ∈ I, ball (y i) (ρ i)) := by
  sorry

/-- The capacity of an open ball. -/
theorem capacity_ball (hd : 3 ≤ d) (hr : 0 ≤ r) (a : Space d) :
    capacity (ball a r) = ENNReal.ofReal (r ^ (d - 2)) := by
  sorry

end PD
