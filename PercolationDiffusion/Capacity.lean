/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Defs
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.ShellPotential
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Newtonian capacity

Potentials and the capacity of `Defs.lean`. The uniform probability measure on the sphere of centre
`a` and radius `r` has potential `max(|x - a|, r)^(2-d)`; hence balls have capacity `r^(d-2)`, and a
measure with potential at most `C` gives mass at most `C cap E` to `E`. The last section is the
superadditivity property (18) of Aikawa and Borichev. Blueprint: `blueprint/M02_Capacity.md`.

## Implementation notes

* In (18) the set `I` may be infinite: the measure is a `Measure.sum` over `I`, so no reduction to
  finite `I` is made.
* In (18) the potential is bounded term by term: the `i`-th term is at most the potential of
  Lebesgue measure on the large ball, plus `2^(d-2)` on that ball only.
* In (18) the radius of the ball containing the large balls is bounded with the hypothesis
  `ρᵢ ≤ 1 / √(σ_d 2^d)`, instead of first showing `ρᵢ ≤ 1`.
* `mul_capacity_le` reduces to finite `s < t` (`ENNReal.mul_le_of_forall_lt`), so `t = ∞` needs
  no separate argument; `capacity_closedBall` with `r = 0` applies it with `t = ∞` to `dirac a`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology Pointwise

namespace PD

variable {d : ℕ} {E F : Set (Space d)} {μ ν : Measure (Space d)} {a x : Space d} {r : ℝ}

/-! ### Potentials -/

/-- The kernel `(x, y) ↦ |x - y|^(2-d)` is measurable. -/
theorem measurable_kernel :
    Measurable fun p : Space d × Space d ↦ (edist p.1 p.2 ^ (d - 2))⁻¹ :=
  ((continuous_fst.edist continuous_snd).measurable.pow_const _).inv

private theorem measurable_kernel_left (x : Space d) :
    Measurable fun y : Space d ↦ (edist x y ^ (d - 2))⁻¹ :=
  (((continuous_const.edist continuous_id).measurable).pow_const _).inv

/-- The potential of an s-finite measure is measurable. -/
theorem measurable_potential [SFinite μ] : Measurable (potential μ) := by
  exact measurable_kernel.lintegral_prod_right'

/-- The potential of an arbitrary measure is lower semicontinuous. -/
theorem lowerSemicontinuous_potential (μ : Measure (Space d)) :
    LowerSemicontinuous (potential μ) := by
  intro x
  refine lowerSemicontinuousAt_iff_le_liminf.2 ?_
  have hc : ∀ y : Space d, Continuous fun x' : Space d ↦ (edist x' y ^ (d - 2))⁻¹ := fun y ↦
    ((ENNReal.continuous_pow _).comp (continuous_id.edist continuous_const)).inv
  calc potential μ x = ∫⁻ y, liminf (fun x' ↦ (edist x' y ^ (d - 2))⁻¹) (𝓝 x) ∂μ :=
        lintegral_congr fun y ↦ ((hc y).tendsto x).liminf_eq.symm
    _ ≤ liminf (potential μ) (𝓝 x) := lintegral_liminf_le fun x' ↦ measurable_kernel_left x'

/-- Potentials are additive in the measure. -/
theorem potential_add (μ ν : Measure (Space d)) (x : Space d) :
    potential (μ + ν) x = potential μ x + potential ν x := by
  exact lintegral_add_measure _ _ _

/-- Potentials are homogeneous in the measure. -/
theorem potential_smul (c : ℝ≥0∞) (μ : Measure (Space d)) (x : Space d) :
    potential (c • μ) x = c * potential μ x := by
  exact lintegral_smul_measure _ _

/-- Potentials are countably additive in the measure. -/
theorem potential_sum {ι : Type*} (m : ι → Measure (Space d)) (x : Space d) :
    potential (Measure.sum m) x = ∑' i, potential (m i) x := by
  exact lintegral_sum_measure _ _

/-- Potentials are monotone in the measure. -/
theorem potential_mono (h : μ ≤ ν) (x : Space d) : potential μ x ≤ potential ν x := by
  exact lintegral_mono' h le_rfl

/-- The symmetry of the mutual energy of two measures. -/
theorem lintegral_potential_comm [SFinite μ] [SFinite ν] :
    ∫⁻ x, potential μ x ∂ν = ∫⁻ x, potential ν x ∂μ := by
  unfold potential
  rw [lintegral_lintegral_swap]
  · simp_rw [edist_comm]
  · exact measurable_kernel.aemeasurable

/-! ### The kernel and the Newtonian kernel of Tau Ceti -/

private theorem kernel_eq_ofReal {x y : Space d} (h : x ≠ y) :
    (edist x y ^ (d - 2))⁻¹ = ENNReal.ofReal ((dist x y ^ (d - 2))⁻¹) := by
  have h0 : 0 < dist x y := dist_pos.2 h
  rw [edist_dist, ← ENNReal.ofReal_pow h0.le, ENNReal.ofReal_inv_of_pos (pow_pos h0 _)]

private theorem inv_dist_pow_eq (hd : 3 ≤ d) (x y : Space d) :
    (dist x y ^ (d - 2))⁻¹ = (d * ((d : ℝ) - 2) * volume.real (ball (0 : Space d) 1)) *
      TauCeti.newtonianKernel d (x - y) := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : (d * ((d : ℝ) - 2) * volume.real (ball (0 : Space d) 1)) ≠ 0 :=
    (mul_pos (mul_pos (by linarith) (by linarith)) (TauCeti.volume_real_unitBall_pos d)).ne'
  have he : (2 : ℝ) - d = -((d - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [TauCeti.newtonianKernel_def, ← mul_assoc, mul_inv_cancel₀ hK, one_mul, he,
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, dist_eq_norm]

private theorem toSphere_univ_ne_zero (hd : d ≠ 0) :
    (volume : Measure (Space d)).toSphere univ ≠ 0 := by
  have h : 0 < (volume : Measure (Space d)).toSphere.real univ := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
    exact mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)) (TauCeti.volume_real_unitBall_pos d)
  exact fun h0 ↦ by simp [measureReal_def, h0] at h

/-! ### The uniform measure on a sphere -/

/-- The uniform probability measure on the sphere of centre `a` and radius `r`. -/
def sphereMeasure (a : Space d) (r : ℝ) : Measure (Space d) :=
  ((volume : Measure (Space d)).toSphere univ)⁻¹ •
    (volume : Measure (Space d)).toSphere.map
      fun θ : sphere (0 : Space d) 1 ↦ a + r • (θ : Space d)

/-- `sphereMeasure a r` is a probability measure. -/
theorem isProbabilityMeasure_sphereMeasure (hd : 3 ≤ d) (a : Space d) (r : ℝ) :
    IsProbabilityMeasure (sphereMeasure a r) := by
  refine ⟨?_⟩
  have hm : Measurable fun θ : sphere (0 : Space d) 1 ↦ a + r • (θ : Space d) := by fun_prop
  rw [sphereMeasure, smul_apply, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel (toSphere_univ_ne_zero (by omega)) (measure_ne_top _ _)]

/-- `sphereMeasure a r` is carried by the sphere. -/
theorem sphereMeasure_compl_sphere (hr : 0 ≤ r) (a : Space d) :
    sphereMeasure a r (sphere a r)ᶜ = 0 := by
  have hm : Measurable fun θ : sphere (0 : Space d) 1 ↦ a + r • (θ : Space d) := by fun_prop
  have h : (fun θ : sphere (0 : Space d) 1 ↦ a + r • (θ : Space d)) ⁻¹' (sphere a r)ᶜ = ∅ := by
    refine eq_empty_of_forall_notMem fun θ hθ ↦ hθ ?_
    simp [norm_smul, abs_of_nonneg hr]
  rw [sphereMeasure, smul_apply, Measure.map_apply hm isClosed_sphere.measurableSet.compl,
    h, measure_empty, smul_zero]

/-- **Newton's theorem.** The potential of the uniform measure on a sphere is
`max(|x - a|, r)^(2-d)`. -/
theorem potential_sphereMeasure (hd : 3 ≤ d) (hr : 0 < r) (a x : Space d) :
    potential (sphereMeasure a r) x = ENNReal.ofReal ((max (dist x a) r ^ (d - 2))⁻¹) := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set σ := (volume : Measure (Space d)).toSphere
  set K := d * ((d : ℝ) - 2) * volume.real (ball (0 : Space d) 1) with hKdef
  have hm : Measurable fun θ : sphere (0 : Space d) 1 ↦ a + r • (θ : Space d) := by fun_prop
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hnull : ∀ᵐ θ : sphere (0 : Space d) 1 ∂σ, x ≠ a + r • (θ : Space d) := by
    have hs : {θ : sphere (0 : Space d) 1 | x = a + r • (θ : Space d)}.Subsingleton := by
      intro θ hθ θ' hθ'
      exact Subtype.ext (smul_right_injective (Space d) hr.ne'
        (add_left_cancel (hθ.symm.trans hθ')))
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rcases hs.eq_empty_or_singleton with h | ⟨p, h⟩
    · rw [h, measure_empty]
    · rw [h]
      exact Measure.toSphere_singleton _ (by rw [finrank_euclideanSpace_fin]; omega) p
  have heq : ∀ θ : sphere (0 : Space d) 1, (dist x (a + r • (θ : Space d)) ^ (d - 2))⁻¹ =
      K * TauCeti.newtonianKernel d ((x - a) - r • (θ : Space d)) := fun θ ↦ by
    rw [inv_dist_pow_eq hd, sub_add_eq_sub_sub]
  have hint : Integrable (fun θ : sphere (0 : Space d) 1 ↦
      (dist x (a + r • (θ : Space d)) ^ (d - 2))⁻¹) σ := by
    simp_rw [heq]
    exact (TauCeti.integrable_toSphere_newtonianKernel_sub_smul (x - a) hr.le).const_mul K
  have hmax : 0 < max (dist x a) r := lt_max_of_lt_right hr
  have hval : ∫ θ : sphere (0 : Space d) 1, (dist x (a + r • (θ : Space d)) ^ (d - 2))⁻¹ ∂σ =
      σ.real univ * (max (dist x a) r ^ (d - 2))⁻¹ := by
    simp_rw [heq]
    rw [integral_const_mul, TauCeti.integral_newtonianKernel_sub_smul_sphere (by omega) _ hr.le,
      ← dist_eq_norm, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, hKdef]
    have he : (2 : ℝ) - d = -((d - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [he, Real.rpow_neg hmax.le, Real.rpow_natCast]
    have : (d : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  have hl : ∫⁻ θ : sphere (0 : Space d) 1, (edist x (a + r • (θ : Space d)) ^ (d - 2))⁻¹ ∂σ =
      σ univ * ENNReal.ofReal ((max (dist x a) r ^ (d - 2))⁻¹) := by
    rw [lintegral_congr_ae (hnull.mono fun θ hθ ↦ kernel_eq_ofReal hθ),
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun θ ↦ by positivity), hval,
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  unfold potential sphereMeasure
  rw [lintegral_smul_measure, lintegral_map (measurable_kernel_left _) hm, hl, smul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel (toSphere_univ_ne_zero (by omega)) (measure_ne_top _ _),
    one_mul]

private theorem potential_restrict_ball_eq (hd : 3 ≤ d) (a x : Space d) {R : ℝ}
    (hpos : 0 < ∫ y in ball a R, (dist x y ^ (d - 2))⁻¹) :
    potential (volume.restrict (ball a R)) x =
      ENNReal.ofReal (∫ y in ball a R, (dist x y ^ (d - 2))⁻¹) := by
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hae : ∀ᵐ y ∂volume.restrict (ball a R), x ≠ y :=
    ae_restrict_of_ae ((Measure.ae_ne volume x).mono fun _ h ↦ h.symm)
  rw [potential, lintegral_congr_ae (hae.mono fun y hy ↦ kernel_eq_ofReal hy),
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero hpos.ne')
      (ae_of_all _ fun y ↦ by positivity)]

private theorem setIntegral_ball_inv_dist_pow (hd : 3 ≤ d) (a x : Space d) (R : ℝ) :
    ∫ y in ball a R, (dist x y ^ (d - 2))⁻¹ =
      (d * ((d : ℝ) - 2) * volume.real (ball (0 : Space d) 1)) *
        ∫ y in ball a R, TauCeti.newtonianKernel d (x - y) := by
  simp_rw [inv_dist_pow_eq hd x]
  rw [integral_const_mul]

private theorem setIntegral_ball_inv_dist_pow_of_le (hd : 3 ≤ d) {a x : Space d} {R : ℝ}
    (hx : R ≤ dist x a) :
    ∫ y in ball a R, (dist x y ^ (d - 2))⁻¹ =
      volume.real (ball a R) * (dist x a ^ (d - 2))⁻¹ := by
  rw [setIntegral_ball_inv_dist_pow hd, inv_dist_pow_eq hd x a,
    TauCeti.setIntegral_ball_newtonianKernel_sub_of_le_norm_sub (by rwa [← dist_eq_norm])]
  ring

/-- The potential of Lebesgue measure on a ball, at a point outside: the mass can be moved to the
centre. -/
theorem potential_restrict_ball_of_le_dist (hd : 3 ≤ d) (hr : 0 < r) (hx : r ≤ dist x a) :
    potential (volume.restrict (ball a r)) x =
      volume (ball a r) * ENNReal.ofReal ((dist x a ^ (d - 2))⁻¹) := by
  have hint := setIntegral_ball_inv_dist_pow_of_le hd hx
  have hpos : 0 < ∫ y in ball a r, (dist x y ^ (d - 2))⁻¹ := by
    rw [hint]
    exact mul_pos (Metric.measureReal_ball_pos volume a hr)
      (inv_pos.2 (pow_pos (hr.trans_le hx) _))
  rw [potential_restrict_ball_eq hd a x hpos, hint, ENNReal.ofReal_mul measureReal_nonneg,
    ofReal_measureReal measure_ball_lt_top.ne]

/-- The potential of Lebesgue measure on a ball is bounded. -/
theorem exists_potential_restrict_ball_le (hd : 3 ≤ d) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ a x : Space d, potential (volume.restrict (ball a R)) x ≤ C := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨0, fun a x ↦ by simp [ball_eq_empty.2 hR, potential]⟩
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set K := d * ((d : ℝ) - 2) * volume.real (ball (0 : Space d) 1) with hKdef
  have hK : 0 < K :=
    mul_pos (mul_pos (by linarith) (by linarith)) (TauCeti.volume_real_unitBall_pos d)
  set A := volume.real (ball (0 : Space d) R) * (R ^ (d - 2))⁻¹ with hA
  set B := K * (R ^ 2 / (d * (d - 2)) + R ^ 2 / (2 * d))
  refine ⟨(max A B).toNNReal, fun a x ↦ ?_⟩
  suffices h : 0 < ∫ y in ball a R, (dist x y ^ (d - 2))⁻¹ ∧
      ∫ y in ball a R, (dist x y ^ (d - 2))⁻¹ ≤ max A B by
    rw [potential_restrict_ball_eq hd a x h.1]
    exact ENNReal.ofReal_le_ofReal h.2
  rcases le_or_gt R (dist x a) with hx | hx
  · rw [setIntegral_ball_inv_dist_pow_of_le hd hx]
    refine ⟨mul_pos (Metric.measureReal_ball_pos volume a hR)
      (inv_pos.2 (pow_pos (hR.trans_le hx) _)),
      le_max_of_le_left ?_⟩
    rw [hA, Measure.addHaar_real_ball_center]
    gcongr
  · have hx' : ‖x - a‖ ≤ R := by rw [← dist_eq_norm]; exact hx.le
    rw [setIntegral_ball_inv_dist_pow hd,
      TauCeti.setIntegral_ball_newtonianKernel_sub_of_norm_sub_le (by omega) hx', ← hKdef]
    have h1 : 0 ≤ R ^ 2 - ‖x - a‖ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hx' 2)
    have h2 : (0 : ℝ) < d - 2 := by linarith
    have : (0 : ℝ) < d := by linarith
    refine ⟨mul_pos hK (add_pos_of_pos_of_nonneg (by positivity) (by positivity)),
      le_max_of_le_right ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    gcongr
    exact sub_le_self _ (sq_nonneg _)

/-! ### Capacity -/

/-- A measure with potential at least `1` on `E` bounds the capacity of `E`. -/
theorem capacity_le (h : ∀ x ∈ E, 1 ≤ potential μ x) : capacity E ≤ μ univ := by
  exact iInf₂_le μ h

/-- A measure with potential at least `t` on `E` bounds the capacity of `E`. -/
theorem mul_capacity_le {t : ℝ≥0∞} (h : ∀ x ∈ E, t ≤ potential μ x) :
    t * capacity E ≤ μ univ := by
  refine ENNReal.mul_le_of_forall_lt fun s hs b hb ↦ ?_
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have hstop : s ≠ ∞ := hs.ne_top
  have hcap : capacity E ≤ (s⁻¹ • μ) univ := capacity_le fun x hx ↦ by
    rw [potential_smul, ← ENNReal.inv_mul_cancel hs0 hstop]
    gcongr
    exact hs.le.trans (h x hx)
  calc s * b ≤ s * (s⁻¹ • μ) univ := by gcongr; exact hb.le.trans hcap
    _ = μ univ := by
        rw [smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hs0 hstop, one_mul]

/-- Capacity is monotone. -/
@[gcongr]
theorem capacity_mono (h : E ⊆ F) : capacity E ≤ capacity F := by
  exact le_iInf₂ fun _ hμ ↦ capacity_le fun x hx ↦ hμ x (h hx)

/-- The empty set has capacity `0`. -/
@[simp]
theorem capacity_empty : capacity (∅ : Set (Space d)) = 0 := by
  exact le_antisymm ((capacity_le (μ := 0) (by simp)).trans (by simp)) bot_le

/-- Capacity is countably subadditive. -/
theorem capacity_iUnion_le {ι : Type*} [Countable ι] (E : ι → Set (Space d)) :
    capacity (⋃ i, E i) ≤ ∑' i, capacity (E i) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  obtain ⟨ε', hε', hsum⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ι
  have h : ∀ i, ∃ μ : Measure (Space d), (∀ x ∈ E i, 1 ≤ potential μ x) ∧
      μ univ < capacity (E i) + ε' i := fun i ↦ by
    have : capacity (E i) < capacity (E i) + ε' i :=
      ENNReal.lt_add_right ((le_tsum (fun j ↦ capacity (E j)) i).trans_lt hfin).ne
        (ENNReal.coe_ne_zero.2 (hε' i).ne')
    conv_lhs at this => rw [capacity]
    simpa only [iInf_lt_iff, exists_prop] using this
  choose μ hμ hmass using h
  have hcap : capacity (⋃ i, E i) ≤ Measure.sum μ univ := capacity_le fun x hx ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [potential_sum]
    exact (hμ i x hi).trans (le_tsum (fun j ↦ potential (μ j) x) i)
  refine hcap.trans ?_
  rw [Measure.sum_apply _ MeasurableSet.univ]
  refine (tsum_le_tsum fun i ↦ (hmass i).le).trans ?_
  rw [tsum_add]
  gcongr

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
  have hm : d - 2 ≠ 0 := by omega
  rcases hr.eq_or_lt with rfl | hr
  · have h : ∞ * capacity (closedBall a 0) ≤ Measure.dirac a univ := by
      refine mul_capacity_le fun x hx ↦ ?_
      rw [closedBall_zero, mem_singleton_iff] at hx
      rw [potential, lintegral_dirac' a (measurable_kernel_left _), hx, edist_self,
        zero_pow hm, ENNReal.inv_zero]
    rw [zero_pow hm, ENNReal.ofReal_zero]
    by_contra h0
    rw [ENNReal.top_mul h0, measure_univ] at h
    exact ENNReal.one_ne_top (top_le_iff.1 h)
  have := isProbabilityMeasure_sphereMeasure hd a r
  have hrm : 0 < r ^ (d - 2) := pow_pos hr _
  refine le_antisymm ?_ ?_
  · refine (capacity_le (μ := ENNReal.ofReal (r ^ (d - 2)) • sphereMeasure a r)
      fun x hx ↦ ?_).trans (by simp)
    rw [potential_smul, potential_sphereMeasure hd hr, max_eq_right (mem_closedBall.1 hx),
      ← ENNReal.ofReal_mul hrm.le, mul_inv_cancel₀ hrm.ne', ENNReal.ofReal_one]
  · have hpot : ∀ x, potential (sphereMeasure a r) x ≤ ((r ^ (d - 2))⁻¹.toNNReal : ℝ≥0∞) := by
      intro x
      rw [potential_sphereMeasure hd hr]
      refine ENNReal.ofReal_le_ofReal ?_
      gcongr
      exact le_max_right _ _
    have h1 : sphereMeasure a r (closedBall a r) = 1 := by
      rw [← prob_compl_eq_zero_iff isClosed_closedBall.measurableSet]
      exact measure_mono_null (compl_subset_compl.2 sphere_subset_closedBall)
        (sphereMeasure_compl_sphere hr.le a)
    have h2 := measure_le_mul_capacity hpot (closedBall a r)
    rw [h1] at h2
    change 1 ≤ ENNReal.ofReal (r ^ (d - 2))⁻¹ * _ at h2
    have h3 := mul_le_mul_right h2 (ENNReal.ofReal (r ^ (d - 2)))
    rwa [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul hrm.le, mul_inv_cancel₀ hrm.ne',
      ENNReal.ofReal_one, one_mul] at h3

/-- The capacity of an open ball. -/
theorem capacity_ball (hd : 3 ≤ d) (hr : 0 ≤ r) (a : Space d) :
    capacity (ball a r) = ENNReal.ofReal (r ^ (d - 2)) := by
  have hm : d - 2 ≠ 0 := by omega
  refine le_antisymm ((capacity_mono ball_subset_closedBall).trans_eq
    (capacity_closedBall hd hr a)) ?_
  rcases hr.eq_or_lt with rfl | hr
  · simp [hm]
  have ht : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (s ^ (d - 2))) (𝓝[<] r)
      (𝓝 (ENNReal.ofReal (r ^ (d - 2)))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_pow _)).tendsto r).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs
  rw [← capacity_closedBall hd hs.1.le a]
  exact capacity_mono (closedBall_subset_ball hs.2)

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
  obtain ⟨R, hR⟩ := hE.subset_closedBall (0 : Space d)
  refine (capacity_mono (hR.trans (closedBall_subset_closedBall (le_max_left R 0)))).trans_lt ?_
  rw [capacity_closedBall hd (le_max_right R 0)]
  exact ENNReal.ofReal_lt_top

/-- Capacity is outer regular. -/
theorem exists_isOpen_capacity_lt {t : ℝ≥0∞} (h : capacity E < t) :
    ∃ U, IsOpen U ∧ E ⊆ U ∧ capacity U < t := by
  obtain ⟨μ, hμ, hmass⟩ : ∃ μ : Measure (Space d), (∀ x ∈ E, 1 ≤ potential μ x) ∧ μ univ < t := by
    conv_lhs at h => rw [capacity]
    simpa only [iInf_lt_iff, exists_prop] using h
  obtain ⟨c, hc, hct⟩ : ∃ c : ℝ≥0∞, 1 < c ∧ c * μ univ < t := by
    rcases eq_or_ne (μ univ) 0 with h0 | h0
    · exact ⟨2, by norm_num, by rw [h0] at hmass ⊢; rwa [mul_zero]⟩
    obtain ⟨s, hs, hst⟩ := exists_between hmass
    have htop : μ univ ≠ ∞ := hmass.ne_top
    refine ⟨s / μ univ, ?_, by rwa [ENNReal.div_mul_cancel h0 htop]⟩
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl htop), one_mul]
  refine ⟨potential (c • μ) ⁻¹' Ioi 1, (lowerSemicontinuous_potential _).isOpen_preimage 1,
    fun x hx ↦ ?_, ?_⟩
  · rw [mem_preimage, mem_Ioi, potential_smul]
    exact hc.trans_le (le_mul_of_one_le_right' (hμ x hx))
  · refine (capacity_le (μ := c • μ) fun x hx ↦ le_of_lt hx).trans_lt ?_
    rwa [smul_apply, smul_eq_mul]

/-- There is one countable family of open sets that computes the capacity of all compact sets. -/
theorem exists_countable_isOpen_capacity (d : ℕ) :
    ∃ 𝒰 : ℕ → Set (Space d), (∀ n, IsOpen (𝒰 n)) ∧
      ∀ K, IsCompact K → ∀ t, capacity K < t → ∃ n, K ⊆ 𝒰 n ∧ capacity (𝒰 n) < t := by
  set B := TopologicalSpace.countableBasis (Space d)
  have : Countable B := (TopologicalSpace.countable_countableBasis (Space d)).to_subtype
  have hbasis := TopologicalSpace.isBasis_countableBasis (Space d)
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset B)
  refine ⟨fun n ↦ ⋃ b ∈ f n, (b : Set (Space d)), fun n ↦ isOpen_biUnion fun b _ ↦
    hbasis.isOpen b.property, fun K hK t ht ↦ ?_⟩
  obtain ⟨U, hU, hKU, hcap⟩ := exists_isOpen_capacity_lt ht
  have hcover : K ⊆ ⋃ b : {b : B // (b : Set (Space d)) ⊆ U}, (b.val : Set (Space d)) := by
    intro x hx
    obtain ⟨v, hv, hxv, hvU⟩ := hbasis.exists_subset_of_mem_open (hKU hx) hU
    exact mem_iUnion.2 ⟨⟨⟨v, hv⟩, hvU⟩, hxv⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover _ (fun b ↦ hbasis.isOpen b.val.property) hcover
  classical
  obtain ⟨n, hn⟩ := hf (T.image Subtype.val)
  refine ⟨n, fun x hx ↦ ?_, (capacity_mono ?_).trans_lt hcap⟩
  · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hT hx)
    exact mem_iUnion₂.2 ⟨b.val, hn ▸ Finset.mem_image_of_mem _ hb, hxb⟩
  · refine iUnion₂_subset fun b hb ↦ ?_
    rw [hn, Finset.mem_image] at hb
    obtain ⟨b', -, rfl⟩ := hb
    exact b'.property

/-! ### Superadditivity: the property (18) of Aikawa and Borichev -/

private theorem volume_ball_abRadius (hd : 3 ≤ d) (y : Space d) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (ball y (volume.real (ball (0 : Space d) 1) ^ (-(1 / d : ℝ)) * ρ ^ (1 - 2 / d : ℝ))) =
      ENNReal.ofReal (ρ ^ (d - 2)) := by
  set σ := volume.real (ball (0 : Space d) 1) with hσdef
  have hσ : 0 < σ := TauCeti.volume_real_unitBall_pos d
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpow : (σ ^ (-(1 / d : ℝ)) * ρ ^ (1 - 2 / d : ℝ)) ^ d = σ⁻¹ * ρ ^ (d - 2) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hσ.le, ← Real.rpow_mul_natCast hρ.le,
      ← Real.rpow_neg_one, ← Real.rpow_natCast ρ (d - 2), Nat.cast_sub (by omega)]
    congr 2
    · field_simp
    · push_cast; field_simp
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [Measure.addHaar_ball volume y (by positivity), finrank_euclideanSpace_fin, hpow,
    ← ofReal_measureReal (measure_ball_lt_top (μ := volume) (x := (0 : Space d))).ne, ← hσdef,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

private theorem two_mul_le_abRadius (hd : 3 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ρ ≤ 1 / √(volume.real (ball (0 : Space d) 1) * 2 ^ d)) :
    2 * ρ ≤ volume.real (ball (0 : Space d) 1) ^ (-(1 / d : ℝ)) * ρ ^ (1 - 2 / d : ℝ) := by
  set σ := volume.real (ball (0 : Space d) 1)
  have hσ : 0 < σ := TauCeti.volume_real_unitBall_pos d
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpow : (σ ^ (-(1 / d : ℝ)) * ρ ^ (1 - 2 / d : ℝ)) ^ d = σ⁻¹ * ρ ^ (d - 2) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hσ.le, ← Real.rpow_mul_natCast hρ.le,
      ← Real.rpow_neg_one, ← Real.rpow_natCast ρ (d - 2), Nat.cast_sub (by omega)]
    congr 2
    · field_simp
    · push_cast; field_simp
  have hsq : ρ ^ 2 * (σ * 2 ^ d) ≤ 1 := by
    have h1 := pow_le_pow_left₀ hρ.le h 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at h1
  refine le_of_pow_le_pow_left₀ (n := d) (by omega) (by positivity) ?_
  rw [hpow, le_inv_mul_iff₀ hσ]
  have hsplit : ρ ^ d = ρ ^ (d - 2) * ρ ^ 2 := (pow_sub_mul_pow ρ (by omega)).symm
  calc σ * (2 * ρ) ^ d = ρ ^ (d - 2) * (ρ ^ 2 * (σ * 2 ^ d)) := by rw [mul_pow, hsplit]; ring
    _ ≤ ρ ^ (d - 2) := mul_le_of_le_one_right (by positivity) hsq

private theorem potential_smul_sphereMeasure_le (hd : 3 ≤ d) (y x : Space d) {ρ r : ℝ}
    (hρ : 0 < ρ) (h2 : 2 * ρ ≤ r) (hvol : volume (ball y r) = ENNReal.ofReal (ρ ^ (d - 2))) :
    potential (ENNReal.ofReal (ρ ^ (d - 2)) • sphereMeasure y (ρ / 2)) x ≤
      potential (volume.restrict (ball y r)) x +
        (ball y r).indicator (fun _ ↦ (2 : ℝ≥0∞) ^ (d - 2)) x := by
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  rw [potential_smul, potential_sphereMeasure hd hρ2]
  by_cases hx : x ∈ ball y r
  · rw [indicator_of_mem hx]
    refine le_add_left ?_
    have h1 : ρ ^ (d - 2) * ((ρ / 2) ^ (d - 2))⁻¹ = 2 ^ (d - 2) := by
      rw [← inv_pow, ← mul_pow]
      congr 1
      field_simp
    calc ENNReal.ofReal (ρ ^ (d - 2)) * ENNReal.ofReal ((max (dist x y) (ρ / 2) ^ (d - 2))⁻¹)
        ≤ ENNReal.ofReal (ρ ^ (d - 2)) * ENNReal.ofReal (((ρ / 2) ^ (d - 2))⁻¹) := by
          gcongr
          exact le_max_right _ _
      _ = 2 ^ (d - 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), h1, ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat]
  · have hxr : r ≤ dist x y := not_lt.1 (mt mem_ball.2 hx)
    rw [indicator_of_notMem hx, add_zero, max_eq_left (by linarith),
      potential_restrict_ball_of_le_dist hd (by linarith) hxr, hvol]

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
  set σ := volume.real (ball (0 : Space d) 1)
  have hσ0 : 0 < σ := TauCeti.volume_real_unitBall_pos d
  set ρ₀ := 1 / √(σ * 2 ^ d)
  set R := 1 + σ ^ (-(1 / d : ℝ)) * ρ₀ ^ (1 - 2 / d : ℝ)
  obtain ⟨C, hC⟩ := exists_potential_restrict_ball_le hd R
  set M : ℝ≥0 := C + 2 ^ (d - 2) with hM
  have hM0 : M ≠ 0 := by simp [hM]
  refine ⟨M⁻¹, inv_pos.2 (pos_iff_ne_zero.2 hM0), fun y ρ I z hρ hsub hsmall hdisj ↦ ?_⟩
  set rad : ℕ → ℝ := fun i ↦ σ ^ (-(1 / d : ℝ)) * ρ i ^ (1 - 2 / d : ℝ)
  set ν : Measure (Space d) :=
    Measure.sum fun i : I ↦ ENNReal.ofReal (ρ i ^ (d - 2)) • sphereMeasure (y i) (ρ i / 2)
  have hsph : ∀ i : I, IsProbabilityMeasure (sphereMeasure (y i) (ρ i / 2)) := fun i ↦
    isProbabilityMeasure_sphereMeasure hd _ _
  have hpot : ∀ x, potential ν x ≤ M := by
    intro x
    have hle : ∀ i : I,
        potential (ENNReal.ofReal (ρ i ^ (d - 2)) • sphereMeasure (y i) (ρ i / 2)) x ≤
          potential (volume.restrict (ball (y i) (rad i))) x +
            (ball (y i) (rad i)).indicator (fun _ ↦ (2 : ℝ≥0∞) ^ (d - 2)) x := fun i ↦
      potential_smul_sphereMeasure_le hd _ x (hρ i i.property)
        (two_mul_le_abRadius hd (hρ i i.property) (hsmall i i.property))
        (volume_ball_abRadius hd _ (hρ i i.property))
    have hdisj' : Pairwise (Function.onFun Disjoint fun i : I ↦ ball (y i) (rad i)) :=
      fun i j hij ↦ hdisj i.property j.property (Subtype.coe_injective.ne hij)
    have hsubR : (⋃ i : I, ball (y i) (rad i)) ⊆ ball z R := by
      refine iUnion_subset fun i ↦ ball_subset_ball' ?_
      have h1 : dist (y i) z < 1 := hsub i i.property (mem_ball_self (hρ i i.property))
      have h2 : rad i ≤ σ ^ (-(1 / d : ℝ)) * ρ₀ ^ (1 - 2 / d : ℝ) := by
        have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
        have he : (0 : ℝ) ≤ 1 - 2 / d := by
          rw [sub_nonneg, div_le_one (by linarith)]; linarith
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hρ i i.property).le (hsmall i i.property) he) (by positivity)
      linarith
    have h1 : ∑' i : I, potential (volume.restrict (ball (y i) (rad i))) x ≤ C := by
      rw [← potential_sum, ← Measure.restrict_iUnion hdisj' fun _ ↦ measurableSet_ball]
      exact (potential_mono (Measure.restrict_mono hsubR le_rfl) x).trans (hC z x)
    have h2 : ∑' i : I, (ball (y i) (rad i)).indicator (fun _ ↦ (2 : ℝ≥0∞) ^ (d - 2)) x ≤
        2 ^ (d - 2) := by
      by_cases h : ∃ i : I, x ∈ ball (y i) (rad i)
      · obtain ⟨i, hi⟩ := h
        rw [tsum_eq_single i fun j hj ↦ indicator_of_notMem
          (fun hxj ↦ (hdisj' hj).le_bot ⟨hxj, hi⟩) _, indicator_of_mem hi]
      · rw [tsum_eq_zero_iff.2 fun i ↦ indicator_of_notMem (fun hi ↦ h ⟨i, hi⟩) _]
        exact zero_le
    rw [potential_sum, hM, ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_ofNat]
    refine (tsum_le_tsum hle).trans ?_
    rw [tsum_add]
    exact add_le_add h1 h2
  have hmass : ∑' i : I, capacity (ball (y i) (ρ i)) ≤ ν (⋃ i ∈ I, ball (y i) (ρ i)) := by
    rw [Measure.sum_apply _ (isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet]
    refine tsum_le_tsum fun i ↦ ?_
    have hρi := hρ i i.property
    have h1 : sphereMeasure (y i) (ρ i / 2) (⋃ j ∈ I, ball (y j) (ρ j)) = 1 := by
      rw [← prob_compl_eq_zero_iff (isOpen_biUnion fun _ _ ↦ isOpen_ball).measurableSet]
      refine measure_mono_null (compl_subset_compl.2 ?_)
        (sphereMeasure_compl_sphere (half_pos hρi).le _)
      exact (sphere_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hρi))).trans
        (subset_biUnion_of_mem (u := fun j ↦ ball (y j) (ρ j)) i.property)
    rw [smul_apply, h1, smul_eq_mul, mul_one, capacity_ball hd hρi.le]
  calc (M⁻¹ : ℝ≥0) * ∑' i : I, capacity (ball (y i) (ρ i))
      ≤ (M⁻¹ : ℝ≥0) * (M * capacity (⋃ i ∈ I, ball (y i) (ρ i))) := by
        gcongr
        exact hmass.trans (measure_le_mul_capacity hpot _)
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hM0, ENNReal.coe_one, one_mul]

end PD
