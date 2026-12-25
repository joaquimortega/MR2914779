/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Capacity
public import PercolationDiffusion.SuperharmonicTools
public import TauCeti.Analysis.PDE.GreenFunction.Representation.Ball
public import TauCeti.Analysis.PDE.GreenFunction.Ball

/-!
# Estimates for the Green kernel of the unit ball

The Green kernel is `TauCeti.ballGreenKernel`, the Poisson kernel `TauCeti.ballPoissonKernel`. The
quotient `G(x, y) / (1 - |y|)` extends continuously to the sphere, by the Poisson kernel.
Blueprint: `blueprint/M04_Green.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {x y : Space d}

/-- The constant `1 / (d (d - 2) σ_d)` of the Newtonian kernel. -/
def newtonConst (d : ℕ) : ℝ :=
  ((d : ℝ) * ((d : ℝ) - 2) * volume.real (ball (0 : Space d) 1))⁻¹

/-- The constant of the Newtonian kernel is positive. -/
theorem newtonConst_pos (hd : 3 ≤ d) : 0 < newtonConst d := by
  sorry

/-- The Newtonian kernel with a natural exponent. -/
theorem newtonianKernel_eq (hd : 3 ≤ d) (x : Space d) :
    newtonianKernel d x = newtonConst d * (‖x‖ ^ (d - 2))⁻¹ := by
  sorry

/-- The quotient of the Green kernel by the distance of `y` to the sphere, extended to the sphere
by the Poisson kernel. -/
def quotientKernel (d : ℕ) (x y : Space d) : ℝ :=
  if ‖y‖ < 1 then ballGreenKernel d x y / (1 - ‖y‖) else ballPoissonKernel d x y

/-- The quotient kernel is nonnegative. -/
theorem quotientKernel_nonneg (hd : 3 ≤ d) (hx : ‖x‖ < 1) (hxy : x ≠ y) :
    0 ≤ quotientKernel d x y := by
  unfold quotientKernel
  split_ifs with h
  · exact div_nonneg (ballGreenKernel_pos (by omega) hx h hxy.symm).le (by linarith)
  · exact (ballPoissonKernel_pos hx hxy).le

/-- The quotient kernel is continuous off the diagonal, up to the sphere in `y`. -/
theorem continuousOn_quotientKernel (hd : 3 ≤ d) :
    ContinuousOn (fun p : Space d × Space d ↦ quotientKernel d p.1 p.2)
      {p | ‖p.1‖ < 1 ∧ ‖p.2‖ ≤ 1 ∧ p.1 ≠ p.2} := by
  sorry

/-- The upper bound `G(x, y) ≤ C (1 - |x|) (1 - |y|) / |x - y|^d`, for the quotient kernel. -/
theorem exists_quotientKernel_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Space d, ‖x‖ < 1 → x ≠ y →
      quotientKernel d x y ≤ C * ((1 - ‖x‖) / ‖x - y‖ ^ d) := by
  sorry

/-- The Green kernel dominates a multiple of the Newtonian kernel for points whose distance is not
much larger than their distances to the sphere. -/
theorem exists_mul_newtonianKernel_le (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Space d, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y →
      ‖x - y‖ ≤ κ * (1 - ‖x‖) → ‖x - y‖ ≤ κ * (1 - ‖y‖) →
      c * (‖x - y‖ ^ (d - 2))⁻¹ ≤ ballGreenKernel d x y := by
  sorry

/-- The quotient kernel is bounded below for poles in the ball of radius `1 / 2`, near the
sphere. -/
theorem exists_le_quotientKernel (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Space d, ‖x‖ ≤ 1 / 2 → 3 / 4 ≤ ‖y‖ → ‖y‖ ≤ 1 →
      c ≤ quotientKernel d x y := by
  set S : Set (Space d × Space d) :=
    closedBall 0 (1 / 2) ×ˢ (closedBall 0 1 ∩ {y | 3 / 4 ≤ ‖y‖})
  have hS : IsCompact S := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  have hsub : S ⊆ {p | ‖p.1‖ < 1 ∧ ‖p.2‖ ≤ 1 ∧ p.1 ≠ p.2} := by
    rintro ⟨x, y⟩ ⟨hx, hy, hy'⟩
    simp only [mem_closedBall_zero_iff, mem_ofPred_eq] at hx hy hy' ⊢
    refine ⟨by linarith, hy, fun h ↦ ?_⟩
    rw [h] at hx; linarith
  have hpos : ∀ p ∈ S, 0 < quotientKernel d p.1 p.2 := by
    rintro ⟨x, y⟩ hp
    obtain ⟨h1, h2, h3⟩ := hsub hp
    simp only at h1 h2 h3 ⊢
    rw [quotientKernel]
    split_ifs with h
    · have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 h3)
      have hx1 : 0 < 1 - ‖x‖ := by linarith
      have hy1 : 0 < 1 - ‖y‖ := by linarith
      obtain ⟨c, hc, hG⟩ := exists_mul_newtonianKernel_le hd
        (κ := ‖x - y‖ / (1 - ‖x‖) + ‖x - y‖ / (1 - ‖y‖)) (by positivity)
      refine div_pos ((by positivity : 0 < c * (‖x - y‖ ^ (d - 2))⁻¹).trans_le
        (hG x y h1 h h3 ?_ ?_)) hy1
      · rw [add_mul, div_mul_cancel₀ _ hx1.ne']; exact le_add_of_nonneg_right (by positivity)
      · rw [add_mul, div_mul_cancel₀ _ hy1.ne']; exact le_add_of_nonneg_left (by positivity)
    · exact ballPoissonKernel_pos h1 h3
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x y hx hy hy1 ↦ ?_⟩
    have : (x, y) ∈ S := ⟨by simpa using hx, by simpa using hy1, hy⟩
    simp [he] at this
  · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne ((continuousOn_quotientKernel hd).mono hsub)
    exact ⟨_, hpos p hp, fun x y hx hy hy1 ↦ hmin (a := (x, y))
      ⟨by simpa using hx, by simpa using hy1, hy⟩⟩

/-- The Green kernel with pole at the centre is at least a multiple of `1 - |y|`. -/
theorem exists_mul_one_sub_le_ballGreenKernel_zero (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Space d, ‖y‖ < 1 → y ≠ 0 →
      c * (1 - ‖y‖) ≤ ballGreenKernel d 0 y := by
  sorry

/-- The Green potential of a `C²` nonnegative density with compact support in the ball is
continuous on the closed ball, vanishes on the sphere, and is nonnegative and superharmonic in the
ball. -/
theorem greenPotential_properties (hd : 3 ≤ d) {f : Space d → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : ∀ y, 0 ≤ f y) (hsupp : tsupport f ⊆ ball 0 1) :
    ContinuousOn (fun x ↦ ∫ y, ballGreenKernel d x y * f y) (closedBall 0 1) ∧
      (∀ x ∈ sphere (0 : Space d) 1, ∫ y, ballGreenKernel d x y * f y = 0) ∧
      (∀ x ∈ ball (0 : Space d) 1, 0 ≤ ∫ y, ballGreenKernel d x y * f y) ∧
      SuperharmonicOn (fun x ↦ ∫ y, ballGreenKernel d x y * f y) (ball 0 1) := by
  sorry

private theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) : ENNReal.ofReal (∫ a, g a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂μ := by
  by_cases hg : Integrable g μ
  · calc _ ≤ ENNReal.ofReal (∫ a, max (g a) 0 ∂μ) :=
          ENNReal.ofReal_le_ofReal (integral_mono hg hg.pos_part fun a ↦ le_max_left _ _)
      _ = ∫⁻ a, ENNReal.ofReal (max (g a) 0) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hg.pos_part (ae_of_all _ fun a ↦ le_max_right _ _)
      _ = _ := by simp
  · simp [integral_undef hg]

/-- The Green potential of a density is at most a multiple of its Newtonian potential. -/
theorem ofReal_greenPotential_le (hd : 3 ≤ d) {f : Space d → ℝ} (hf : Measurable f)
    (hf0 : ∀ y, 0 ≤ f y) (x : Space d) :
    ENNReal.ofReal (∫ y, ballGreenKernel d x y * f y) ≤
      ENNReal.ofReal (newtonConst d) *
        potential (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) x := by
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hk : Measurable fun y : Space d ↦ (edist x y ^ (d - 2))⁻¹ :=
    ((measurable_const.edist measurable_id).pow_const _).inv
  rw [potential, lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal hk,
    ← lintegral_const_mul _ (hf.ennreal_ofReal.mul hk)]
  refine (ofReal_integral_le_lintegral _).trans (lintegral_mono_ae ?_)
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) x)] with y hy
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hy h.symm)
  have h1 := ballGreenKernel_le_newtonianKernel_sub (by omega : d ≠ 1) x y
  rw [newtonianKernel_eq hd, norm_sub_rev] at h1
  have hk' : (edist x y ^ (d - 2))⁻¹ = ENNReal.ofReal ((‖x - y‖ ^ (d - 2))⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hxy.le, edist_dist,
      dist_eq_norm]
  have h2 : ballGreenKernel d x y * f y ≤
      newtonConst d * (f y * (‖x - y‖ ^ (d - 2))⁻¹) := by
    calc _ ≤ newtonConst d * (‖x - y‖ ^ (d - 2))⁻¹ * f y := mul_le_mul_of_nonneg_right h1 (hf0 y)
      _ = _ := by ring
  refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
  rw [ENNReal.ofReal_mul (newtonConst_pos hd).le, ENNReal.ofReal_mul (hf0 y), Pi.mul_apply, hk']

end PD
