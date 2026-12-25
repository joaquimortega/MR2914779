/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Defs
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.ShellPotential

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

private theorem measurable_kernel_left (x : Space d) :
    Measurable fun y : Space d ↦ (edist x y ^ (d - 2))⁻¹ :=
  (((continuous_const.edist continuous_id).measurable).pow_const _).inv

/-- If the potential of `ν` is at most `C` everywhere, then `ν E ≤ C cap E`. -/
theorem measure_le_mul_capacity [SFinite ν] {C : ℝ≥0} (h : ∀ x, potential ν x ≤ C)
    (E : Set (Space d)) : ν E ≤ C * capacity E := by
  rcases eq_or_ne C 0 with rfl | hC
  · have h0 : ∫⁻ y, (edist (0 : Space d) y ^ (d - 2))⁻¹ ∂ν = 0 :=
      le_antisymm ((h 0).trans (by simp)) bot_le
    rw [lintegral_eq_zero_iff (measurable_kernel_left 0)] at h0
    have h1 : ∀ᵐ _ ∂ν, False := h0.mono fun _ hy ↦
      ENNReal.pow_ne_top (edist_ne_top _ _) (ENNReal.inv_eq_zero.1 hy)
    have : ν = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      simpa using ae_iff.1 h1
    simp [this]
  · unfold capacity
    have hC' : (C : ℝ≥0∞) ≠ 0 := by simpa using hC
    rw [ENNReal.mul_iInf_of_ne hC' ENNReal.coe_ne_top]
    refine le_iInf fun μ ↦ ?_
    rw [ENNReal.mul_iInf_of_ne hC' ENNReal.coe_ne_top]
    refine le_iInf fun hμ ↦ ?_
    rcases eq_or_ne (μ univ) ∞ with htop | hfin
    · simp [htop, hC]
    have : IsFiniteMeasure μ := ⟨hfin.lt_top⟩
    calc ν E ≤ ν {x | 1 ≤ potential μ x} := measure_mono hμ
      _ = 1 * ν {x | 1 ≤ potential μ x} := (one_mul _).symm
      _ ≤ ∫⁻ x, potential μ x ∂ν := mul_meas_ge_le_lintegral measurable_potential 1
      _ = ∫⁻ x, potential ν x ∂μ := lintegral_potential_comm
      _ ≤ ∫⁻ _, C ∂μ := lintegral_mono h
      _ = _ := by simp

/-- **The capacity of a closed ball** of radius `r` is `r^(d-2)`. -/
theorem capacity_closedBall (hd : 3 ≤ d) (hr : 0 ≤ r) (a : Space d) :
    capacity (closedBall a r) = ENNReal.ofReal (r ^ (d - 2)) := by
  sorry

/-- The capacity of an open ball. -/
theorem capacity_ball (hd : 3 ≤ d) (hr : 0 ≤ r) (a : Space d) :
    capacity (ball a r) = ENNReal.ofReal (r ^ (d - 2)) := by
  sorry

private theorem capacity_smul_le {α : ℝ} (hα : 0 < α) (E : Set (Space d)) :
    capacity (α • E) ≤ ENNReal.ofReal (α ^ (d - 2)) * capacity E := by
  have h0 : ENNReal.ofReal (α ^ (d - 2)) ≠ 0 := by simpa using pow_pos hα _
  unfold capacity
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun μ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hμ ↦ ?_
  have hm : Measurable fun x : Space d ↦ α • x := measurable_const_smul α
  refine (iInf₂_le (ENNReal.ofReal (α ^ (d - 2)) • μ.map fun x ↦ α • x) ?_).trans ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine (hμ x hx).trans ?_
    unfold potential
    rw [lintegral_smul_measure, lintegral_map (measurable_kernel_left _) hm, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y ↦ ?_
    dsimp only
    rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul, mul_pow, ENNReal.mul_inv, ← mul_assoc]
    · have : ENNReal.ofReal (α ^ (d - 2)) = (‖α‖₊ : ℝ≥0∞) ^ (d - 2) := by
        rw [ENNReal.ofReal_pow hα.le, ← Real.eNorm_of_nonneg hα.le]; rfl
      rw [this, ENNReal.mul_inv_cancel, one_mul]
      · simpa using fun h ↦ absurd h hα.ne'
      · exact ENNReal.pow_ne_top ENNReal.coe_ne_top
    · left; simpa using fun h ↦ absurd h hα.ne'
    · left; exact ENNReal.pow_ne_top ENNReal.coe_ne_top
  · rw [smul_apply, Measure.map_apply hm MeasurableSet.univ]; simp

/-- The scaling law for capacity, `cap (αE) = α^(d-2) cap E`. -/
theorem capacity_smul {α : ℝ} (hα : 0 < α) (E : Set (Space d)) :
    capacity (α • E) = ENNReal.ofReal (α ^ (d - 2)) * capacity E := by
  refine le_antisymm (capacity_smul_le hα E) ?_
  have h := capacity_smul_le (inv_pos.2 hα) (α • E)
  rw [inv_smul_smul₀ hα.ne'] at h
  calc _ ≤ ENNReal.ofReal (α ^ (d - 2)) * (ENNReal.ofReal (α⁻¹ ^ (d - 2)) * capacity (α • E)) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hα _).le, ← mul_pow,
          mul_inv_cancel₀ hα.ne', one_pow, ENNReal.ofReal_one, one_mul]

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

end PD
