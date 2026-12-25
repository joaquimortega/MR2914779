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
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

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
  have : NeZero d := ⟨by omega⟩
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hv : 0 < volume.real (ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  exact inv_pos.2 (mul_pos (mul_pos (by linarith) (by linarith)) hv)

/-- The Newtonian kernel with a natural exponent. -/
theorem newtonianKernel_eq (hd : 3 ≤ d) (x : Space d) :
    newtonianKernel d x = newtonConst d * (‖x‖ ^ (d - 2))⁻¹ := by
  rw [newtonianKernel_def, newtonConst, show (2 : ℝ) - d = -((d - 2 : ℕ) : ℝ) by
    rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_neg (norm_nonneg _),
    Real.rpow_natCast]

/-- The quotient of the Green kernel by the distance of `y` to the sphere, extended to the sphere
by the Poisson kernel. -/
def quotientKernel (d : ℕ) (x y : Space d) : ℝ :=
  if ‖y‖ < 1 then ballGreenKernel d x y / (1 - ‖y‖) else ballPoissonKernel d x y

/-- Mean value bounds for `t ^ (-p)`. -/
private theorem rpow_neg_sub_bounds {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hab : a ≤ b) :
    p * b ^ (-p - 1) * (b - a) ≤ a ^ (-p) - b ^ (-p) ∧
      a ^ (-p) - b ^ (-p) ≤ p * a ^ (-p - 1) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hpos : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht ↦ (ha.trans_le ht.1).ne'
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-p))
    (fun t ↦ -p * t ^ (-p - 1)) hlt
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (hpos t ht))
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hpos t (Ioo_subset_Icc_self ht))))
  have hξ0 : 0 < ξ := ha.trans hξ.1
  have heq : a ^ (-p) - b ^ (-p) = p * ξ ^ (-p - 1) * (b - a) := by
    rw [eq_div_iff (sub_pos.2 hlt).ne'] at h
    linear_combination h
  have h1 : b ^ (-p - 1) ≤ ξ ^ (-p - 1) :=
    Real.rpow_le_rpow_of_nonpos hξ0 hξ.2.le (by linarith)
  have h2 : ξ ^ (-p - 1) ≤ a ^ (-p - 1) :=
    Real.rpow_le_rpow_of_nonpos ha hξ.1.le (by linarith)
  have : 0 ≤ b - a := (sub_pos.2 hlt).le
  rw [heq]
  exact ⟨by gcongr, by gcongr⟩

/-- The square of the distance to the reflected point. -/
private def reflSq (x y : Space d) : ℝ := ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * inner ℝ x y + 1

private theorem reflSq_sub (x y : Space d) :
    reflSq x y - ‖x - y‖ ^ 2 = (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
  rw [reflSq, norm_sub_sq_real]; ring

private theorem norm_sq_rpow {E : Type*} [NormedAddCommGroup E] (z : E) (n : ℕ) :
    (‖z‖ ^ 2) ^ (-((n : ℝ) / 2)) = (‖z‖ ^ n)⁻¹ := by
  rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z),
    show ((2 : ℕ) : ℝ) * -((n : ℝ) / 2) = -(n : ℝ) by push_cast; ring,
    Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]

/-- The Green kernel in terms of the squared distances to the pole and to its reflection. -/
private theorem ballGreenKernel_eq (hd : 3 ≤ d) (x y : Space d) :
    ballGreenKernel d x y = newtonConst d *
      ((‖x - y‖ ^ 2) ^ (-(((d : ℝ) - 2) / 2)) - reflSq x y ^ (-(((d : ℝ) - 2) / 2))) := by
  have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [ballGreenKernel_def, newtonianKernel_eq hd, ballGreenCorrector_def, mul_sub, ← hcast,
    norm_sq_rpow, norm_sub_rev, hcast, newtonConst, reflSq]
  ring_nf

/-- The upper and lower bounds for the quotient kernel. -/
private theorem quotientKernel_bounds (hd : 3 ≤ d) (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1)
    (hxy : x ≠ y) :
    newtonConst d * (((d : ℝ) - 2) / 2) * (1 - ‖x‖ ^ 2) * (1 + ‖y‖) *
        reflSq x y ^ (-(((d : ℝ) - 2) / 2) - 1) ≤ quotientKernel d x y ∧
      quotientKernel d x y ≤ newtonConst d * (((d : ℝ) - 2) / 2) * (1 - ‖x‖ ^ 2) * (1 + ‖y‖) *
        (‖x - y‖ ^ 2) ^ (-(((d : ℝ) - 2) / 2) - 1) := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < ‖x - y‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) 2
  have hsub := reflSq_sub x y
  have hx2 : 0 ≤ 1 - ‖x‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg x) hx.le)
  rcases hy.lt_or_eq with h | h
  · have hy2 : 0 ≤ 1 - ‖y‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg y) hy)
    have hab : ‖x - y‖ ^ 2 ≤ reflSq x y := by
      have := mul_nonneg hx2 hy2
      linarith
    have h1 : 0 < 1 - ‖y‖ := by linarith
    obtain ⟨hl, hu⟩ := rpow_neg_sub_bounds (p := ((d : ℝ) - 2) / 2) (by linarith) ha hab
    have hc := (newtonConst_pos hd).le
    have hba : reflSq x y - ‖x - y‖ ^ 2 = (1 - ‖x‖ ^ 2) * (1 + ‖y‖) * (1 - ‖y‖) := by
      rw [hsub]; ring
    rw [hba] at hl hu
    rw [quotientKernel, ite_eq_left h, ballGreenKernel_eq hd, le_div_iff₀ h1, div_le_iff₀ h1]
    constructor
    · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hl hc)
      ring
    · refine (mul_le_mul_of_nonneg_left hu hc).trans_eq ?_
      ring
  · have hb : reflSq x y = ‖x - y‖ ^ 2 := by
      rw [h] at hsub
      linear_combination hsub
    have hpow : (‖x - y‖ ^ 2) ^ (-(((d : ℝ) - 2) / 2) - 1) = (‖x - y‖ ^ d)⁻¹ := by
      rw [show -(((d : ℝ) - 2) / 2) - 1 = -((d : ℝ) / 2) by ring, norm_sq_rpow]
    have hq : quotientKernel d x y = newtonConst d * (((d : ℝ) - 2) / 2) * (1 - ‖x‖ ^ 2) *
        (1 + ‖y‖) * (‖x - y‖ ^ d)⁻¹ := by
      have h2 : (d : ℝ) - 2 ≠ 0 := by linarith
      rw [quotientKernel, ite_eq_right h.not_lt, ballPoissonKernel_def, h, newtonConst]
      field_simp
      ring
    rw [hb, hpow, hq]
    exact ⟨le_rfl, le_rfl⟩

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
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  have ha : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy))
  have hac : ContinuousAt (fun p : Space d × Space d ↦ ‖p.1 - p.2‖ ^ 2) (x, y) := by fun_prop
  have hbc : ContinuousAt (fun p : Space d × Space d ↦ reflSq p.1 p.2) (x, y) := by
    unfold reflSq; fun_prop
  have hb : reflSq x y ≠ 0 := by
    have h1 := reflSq_sub x y
    have h2 : 0 ≤ (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) :=
      mul_nonneg (sub_nonneg.2 (pow_le_one₀ (norm_nonneg x) hx.le))
        (sub_nonneg.2 (pow_le_one₀ (norm_nonneg y) hy))
    have h3 : 0 < ‖x - y‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) ha.symm
    linarith
  rcases hy.lt_or_eq with h | h
  · have hc : ContinuousAt (fun p : Space d × Space d ↦ newtonConst d *
        ((‖p.1 - p.2‖ ^ 2) ^ (-(((d : ℝ) - 2) / 2)) -
          reflSq p.1 p.2 ^ (-(((d : ℝ) - 2) / 2))) / (1 - ‖p.2‖)) (x, y) :=
      (continuousAt_const.mul ((hac.rpow_const (Or.inl ha)).sub
        (hbc.rpow_const (Or.inl hb)))).div (by fun_prop) (sub_pos.2 h).ne'
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd)
      continuous_const).mem_nhds h] with p (hp : ‖p.2‖ < 1)
    rw [quotientKernel, ite_eq_left hp, ballGreenKernel_eq hd]
  · set q : ℝ := -(((d : ℝ) - 2) / 2) - 1
    set F : Space d × Space d → ℝ := fun p ↦
      newtonConst d * (((d : ℝ) - 2) / 2) * (1 - ‖p.1‖ ^ 2) * (1 + ‖p.2‖)
    have hF : ContinuousAt F (x, y) := by fun_prop
    have hl : ContinuousAt (fun p ↦ F p * reflSq p.1 p.2 ^ q) (x, y) :=
      hF.mul (hbc.rpow_const (Or.inl hb))
    have hu : ContinuousAt (fun p : Space d × Space d ↦ F p * (‖p.1 - p.2‖ ^ 2) ^ q) (x, y) :=
      hF.mul (hac.rpow_const (Or.inl ha))
    have hbound := quotientKernel_bounds hd hx hy hxy
    have hab : reflSq x y = ‖x - y‖ ^ 2 := by
      have := reflSq_sub x y
      rw [h] at this
      linear_combination this
    have hval : quotientKernel d x y = F (x, y) * (‖x - y‖ ^ 2) ^ q :=
      le_antisymm hbound.2 (hab ▸ hbound.1)
    change Tendsto _ _ (𝓝 (quotientKernel d x y))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun p ↦ F p * reflSq p.1 p.2 ^ q) (h := fun p ↦ F p * (‖p.1 - p.2‖ ^ 2) ^ q)
      ?_ ?_ ?_ ?_
    · rw [hval, ← hab]; exact hl.continuousWithinAt
    · rw [hval]; exact hu.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact (quotientKernel_bounds hd hp.1 hp.2.1 hp.2.2).1
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact (quotientKernel_bounds hd hp.1 hp.2.1 hp.2.2).2

/-- The upper bound `G(x, y) ≤ C (1 - |x|) (1 - |y|) / |x - y|^d`, for the quotient kernel. -/
theorem exists_quotientKernel_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Space d, ‖x‖ < 1 → x ≠ y →
      quotientKernel d x y ≤ C * ((1 - ‖x‖) / ‖x - y‖ ^ d) := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc := newtonConst_pos hd
  have h2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  refine ⟨2 * newtonConst d * ((d : ℝ) - 2), by positivity, fun x y hx hxy ↦ ?_⟩
  have hn : 0 < ‖x - y‖ ^ d := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) d
  have : 0 ≤ 1 - ‖x‖ := by linarith
  have hx2 : 1 - ‖x‖ ^ 2 ≤ 2 * (1 - ‖x‖) := by nlinarith [norm_nonneg x]
  have : 0 ≤ 1 - ‖x‖ ^ 2 := sub_nonneg.2 (pow_le_one₀ (norm_nonneg x) hx.le)
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · refine (quotientKernel_bounds hd hx hy hxy).2.trans ?_
    rw [show -(((d : ℝ) - 2) / 2) - 1 = -((d : ℝ) / 2) by ring, norm_sq_rpow, div_eq_mul_inv]
    have h4 : (1 - ‖x‖ ^ 2) * (1 + ‖y‖) ≤ 2 * (1 - ‖x‖) * 2 :=
      mul_le_mul hx2 (by linarith) (by positivity) (by positivity)
    calc _ = newtonConst d * (((d : ℝ) - 2) / 2) * ((1 - ‖x‖ ^ 2) * (1 + ‖y‖)) *
          (‖x - y‖ ^ d)⁻¹ := by ring
      _ ≤ newtonConst d * (((d : ℝ) - 2) / 2) * (2 * (1 - ‖x‖) * 2) * (‖x - y‖ ^ d)⁻¹ := by
          gcongr
      _ = _ := by ring
  · have hP : ballPoissonKernel d x y =
        newtonConst d * ((d : ℝ) - 2) * (1 - ‖x‖ ^ 2) * (‖x - y‖ ^ d)⁻¹ := by
      rw [ballPoissonKernel_def, newtonConst]
      have := h2.ne'
      field_simp
    rw [quotientKernel, ite_eq_right hy.not_gt, hP, div_eq_mul_inv]
    calc _ ≤ newtonConst d * ((d : ℝ) - 2) * (2 * (1 - ‖x‖)) * (‖x - y‖ ^ d)⁻¹ := by gcongr
      _ = _ := by ring

/-- The Green kernel dominates a multiple of the Newtonian kernel for points whose distance is not
much larger than their distances to the sphere. -/
theorem exists_mul_newtonianKernel_le (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Space d, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y →
      ‖x - y‖ ≤ κ * (1 - ‖x‖) → ‖x - y‖ ≤ κ * (1 - ‖y‖) →
      c * (‖x - y‖ ^ (d - 2))⁻¹ ≤ ballGreenKernel d x y := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc := newtonConst_pos hd
  set p : ℝ := ((d : ℝ) - 2) / 2 with hp
  have hp0 : 0 < p := by rw [hp]; linarith
  set l : ℝ := 1 + (κ ^ 2)⁻¹ with hl
  have hl1 : 1 < l := lt_add_of_pos_right 1 (by positivity)
  have hlp : l ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hl1 (neg_lt_zero.2 hp0)
  refine ⟨newtonConst d * (1 - l ^ (-p)), mul_pos hc (sub_pos.2 hlp), ?_⟩
  intro x y hx hy hxy h1 h2
  have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have ha : 0 < ‖x - y‖ ^ 2 := pow_pos hn 2
  have : 0 ≤ 1 - ‖x‖ := by linarith
  have h1y : 0 ≤ 1 - ‖y‖ := by linarith
  have hab : l * ‖x - y‖ ^ 2 ≤ reflSq x y := by
    have h4 : ‖x - y‖ ^ 2 ≤ κ ^ 2 * ((1 - ‖x‖) * (1 - ‖y‖)) :=
      calc ‖x - y‖ ^ 2 = ‖x - y‖ * ‖x - y‖ := sq _
        _ ≤ (κ * (1 - ‖x‖)) * (κ * (1 - ‖y‖)) := mul_le_mul h1 h2 hn.le (by positivity)
        _ = _ := by ring
    have h5 : (1 - ‖x‖) * (1 - ‖y‖) ≤ (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
      refine mul_le_mul ?_ ?_ h1y (sub_nonneg.2 (pow_le_one₀ (norm_nonneg x) hx.le))
      · nlinarith [norm_nonneg x]
      · nlinarith [norm_nonneg y]
    have h6 : (κ ^ 2)⁻¹ * ‖x - y‖ ^ 2 ≤ (1 - ‖x‖) * (1 - ‖y‖) := by
      rw [inv_mul_le_iff₀ (pow_pos hκ 2)]; exact h4
    have h7 := reflSq_sub x y
    rw [hl, add_mul, one_mul]
    linarith
  have hb : reflSq x y ^ (-p) ≤ l ^ (-p) * (‖x - y‖ ^ 2) ^ (-p) := by
    rw [← Real.mul_rpow (by positivity) ha.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hab (neg_nonpos.2 hp0.le)
  have hpow : (‖x - y‖ ^ 2) ^ (-p) = (‖x - y‖ ^ (d - 2))⁻¹ := by
    rw [← norm_sq_rpow (x - y) (d - 2), hp, Nat.cast_sub (by omega), Nat.cast_two]
  rw [ballGreenKernel_eq hd, ← hp, ← hpow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [sub_mul, one_mul]
  exact sub_le_sub_left hb _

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
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc := newtonConst_pos hd
  set p : ℝ := ((d : ℝ) - 2) / 2 with hp
  have hp0 : 0 < p := by rw [hp]; linarith
  refine ⟨newtonConst d * p, mul_pos hc hp0, fun y hy hy0 ↦ ?_⟩
  have ha : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy0) 2
  have hle : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) hy.le
  have h := (rpow_neg_sub_bounds hp0.le ha hle).1
  have hb : reflSq 0 y = 1 := by simp [reflSq]
  rw [ballGreenKernel_eq hd, ← hp, hb, zero_sub, norm_neg, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h) hc.le
  rw [Real.one_rpow, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ hp0.le
  nlinarith [norm_nonneg y]

/-- The Green potential of a `C²` nonnegative density with compact support in the ball is
continuous on the closed ball, vanishes on the sphere, and is nonnegative and superharmonic in the
ball. -/
theorem greenPotential_properties (hd : 3 ≤ d) {f : Space d → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : ∀ y, 0 ≤ f y) (hsupp : tsupport f ⊆ ball 0 1) :
    ContinuousOn (fun x ↦ ∫ y, ballGreenKernel d x y * f y) (closedBall 0 1) ∧
      (∀ x ∈ sphere (0 : Space d) 1, ∫ y, ballGreenKernel d x y * f y = 0) ∧
      (∀ x ∈ ball (0 : Space d) 1, 0 ≤ ∫ y, ballGreenKernel d x y * f y) ∧
      SuperharmonicOn (fun x ↦ ∫ y, ballGreenKernel d x y * f y) (ball 0 1) := by
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hc := continuousOn_integral_ballGreenKernel_mul hf.continuous hsupp
  refine ⟨hc, fun x hx ↦ ?_, fun x hx ↦ ?_,
    hc.mono ball_subset_closedBall, fun x hx ↦ ?_⟩
  · exact integral_ballGreenKernel_mul_eq_zero_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hx)
  · rw [mem_ball_zero_iff] at hx
    refine integral_nonneg_of_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) x)] with y hy
    rcases eq_or_ne (f y) 0 with h | h
    · simp [h]
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (hsupp (subset_tsupport f h))
    exact mul_nonneg (ballGreenKernel_pos (by omega) hx hy1 hy).le (hf0 y)
  · set u : Space d → ℝ := fun x ↦ ∫ y, ballGreenKernel d x y * f y
    have hu : ContDiffOn ℝ 2 u (ball 0 1) :=
      contDiffOn_integral_ballGreenKernel_mul (k := 2) hf hsupp
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hx)
    filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
    have hρs : closedBall x ρ ⊆ ball 0 1 := (closedBall_subset_closedBall hρ.2.le).trans hsub
    have h := le_setAverage_ball_of_laplacian_nonneg (μ := volume) (f := -u) (x₀ := x) (R := ρ)
      (hu.neg.mono (ball_subset_closedBall.trans hρs))
      ((hc.mono (hρs.trans ball_subset_closedBall)).neg) (fun z hz ↦ ?_) hρ.1
    · rw [show ⨍ y in ball x ρ, (-u) y = -⨍ y in ball x ρ, u y from integral_neg _] at h
      exact neg_le_neg_iff.1 h
    · have hz1 := hρs (ball_subset_closedBall hz)
      rw [InnerProductSpace.laplacian_neg, Pi.neg_apply,
        laplacian_integral_ballGreenKernel_mul (by omega) (by omega) hf hsupp hz1, neg_neg]
      exact hf0 z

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
