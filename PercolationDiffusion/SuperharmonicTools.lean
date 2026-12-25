/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Superharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Superharmonic functions: averages, sums and dilations

The definition of `PD.SuperharmonicOn` asks for the super-mean-value property on small balls only.
Here a continuous superharmonic function is compared with the harmonic function with the same values
on any sphere whose closed ball lies in the open set. It follows that the super-mean-value property
holds on all such spheres and balls, that locally uniformly convergent series of superharmonic
functions are superharmonic, and that dilations preserve superharmonicity. These facts are used for
Lemma 1 of Carroll, O'Donovan and Ortega-Cerdà, *On Lundh's percolation diffusion* (p. 1992).
Blueprint: `blueprint/M01_Bridge.md`.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped Topology Pointwise

namespace PD

variable {d : ℕ} {U : Set (Space d)} {v : Space d → ℝ} {x : Space d} {s : ℝ}

/-- On a ball whose closed ball lies in `U`, a superharmonic function on `U` is at least the
harmonic function with the same values on the sphere. -/
theorem SuperharmonicOn.exists_harmonicOnNhd_ball_le (hd : d ≠ 0) (hv : SuperharmonicOn v U)
    (hs : 0 < s) (hU : closedBall x s ⊆ U) :
    ∃ H : Space d → ℝ, HarmonicOnNhd H (ball x s) ∧ ContinuousOn H (closedBall x s) ∧
      EqOn H v (sphere x s) ∧ ∀ y ∈ ball x s, H y ≤ v y := by
  obtain ⟨H, hH, hHc, hHv⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (c := x) (r := s) (hv.continuousOn.mono (sphere_subset_closedBall.trans hU))
  have hfr : frontier (ball x s) = sphere x s := frontier_ball x hs.ne'
  exact ⟨H, hH, hHc, hHv,
    (hv.mono (ball_subset_closedBall.trans hU)).le_of_frontier_of_continuousWithinAt hd
      isOpen_ball isBounded_ball hH
      (fun z hz ↦ (hHc z (sphere_subset_closedBall (hfr ▸ hz))).mono ball_subset_closedBall)
      (fun z hz ↦ ((hv.continuousOn.mono hU) z (sphere_subset_closedBall (hfr ▸ hz))).mono
        ball_subset_closedBall)
      (fun z hz ↦ (hHv (hfr ▸ hz)).le)⟩

/-- The mean of a superharmonic function on a sphere is at most its value at the centre. -/
theorem SuperharmonicOn.integral_sphere_le_of_closedBall (hd : d ≠ 0) (hv : SuperharmonicOn v U)
    (hs : 0 < s) (hU : closedBall x s ⊆ U) :
    ∫ θ : sphere (0 : Space d) 1, v (x + s • (θ : Space d)) ∂volume.toSphere ≤
      (volume : Measure (Space d)).toSphere.real univ * v x := by
  obtain ⟨H, hH, hHc, hHv, hle⟩ := hv.exists_harmonicOnNhd_ball_le hd hs hU
  have hm := hH.integral_toSphere_eq_of_continuousOn (μ := volume) hHc hs
  rw [smul_eq_mul] at hm
  have hsp : ∀ θ : sphere (0 : Space d) 1, H (x + s • (θ : Space d)) = v (x + s • (θ : Space d)) :=
    fun θ ↦ hHv (by simp [norm_smul, abs_of_pos hs])
  simp_rw [hsp] at hm
  rw [hm]
  exact mul_le_mul_of_nonneg_left (hle x (mem_ball_self hs)) measureReal_nonneg

/-- The integral of a superharmonic function over a ball is at most the volume of the ball times
its value at the centre. -/
theorem SuperharmonicOn.setIntegral_ball_le (hd : d ≠ 0) (hv : SuperharmonicOn v U)
    (hU : closedBall x s ⊆ U) : ∫ y in ball x s, v y ≤ volume.real (ball x s) * v x := by
  have : NeZero d := ⟨hd⟩
  have hc : ContinuousOn (fun y ↦ v (x + y)) (closedBall 0 s) :=
    (hv.continuousOn.mono hU).comp (by fun_prop) fun y hy ↦ by simpa using hy
  have hi : IntegrableOn (fun y ↦ v (x + y)) (ball 0 s) :=
    (hc.integrableOn_compact (isCompact_closedBall 0 s)).mono_set ball_subset_closedBall
  have hic : IntegrableOn (fun _ : Space d ↦ v x) (ball 0 s) :=
    integrableOn_const measure_ball_lt_top.ne
  have hT : ∫ y in ball x s, v y = ∫ y in ball (0 : Space d) s, v (x + y) := by
    simp only [setIntegral_ball_eq_setIntegral_ball_zero_add v x, add_comm x]
  have h1 := setIntegral_ball_zero_eq_integral_Ioo (μ := volume) hi
  have h2 := setIntegral_ball_zero_eq_integral_Ioo (μ := volume) hic
  have hi1 : IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ (Space d) - 1) •
      ∫ θ : sphere (0 : Space d) 1, v (x + r • (θ : Space d)) ∂volume.toSphere) (Ioo 0 s) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact (continuous_pow _).continuousOn.smul
      (ContinuousOn.integral_toSphere_smul (f := fun y ↦ v (x + y)) hc)
  have hi2 : IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ (Space d) - 1) •
      ∫ _ : sphere (0 : Space d) 1, v x ∂volume.toSphere) (Ioo 0 s) :=
    (((continuous_pow _).smul continuous_const).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  calc ∫ y in ball x s, v y ≤ ∫ _ in ball (0 : Space d) s, v x := by
        rw [hT]
        refine h1.trans_le (le_trans ?_ h2.ge)
        refine setIntegral_mono_on hi1 hi2 measurableSet_Ioo fun r hr ↦ ?_
        refine smul_le_smul_of_nonneg_left ?_ (pow_nonneg hr.1.le _)
        rw [integral_const, smul_eq_mul]
        exact hv.integral_sphere_le_of_closedBall hd hr.1
          ((closedBall_subset_closedBall hr.2.le).trans hU)
    _ = volume.real (ball x s) * v x := by
        rw [setIntegral_const, smul_eq_mul, Measure.addHaar_real_ball_center volume x]

/-- The average of a superharmonic function on a ball is at most its value at the centre. -/
theorem SuperharmonicOn.setAverage_ball_le (hd : d ≠ 0) (hv : SuperharmonicOn v U) (hs : 0 < s)
    (hU : closedBall x s ⊆ U) : ⨍ y in ball x s, v y ≤ v x := by
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ (measureReal_ball_pos volume x hs)]
  exact hv.setIntegral_ball_le hd hU

/-- The sum of a locally uniformly convergent series of superharmonic functions is
superharmonic. -/
theorem superharmonicOn_tsum {ι : Type*} [Countable ι] {k : ι → Space d → ℝ} (hU : IsOpen U)
    (hd : d ≠ 0) (hv : ∀ n, SuperharmonicOn (k n) U)
    (hs : ∀ x s, closedBall x s ⊆ U →
      ∃ u : ι → ℝ, Summable u ∧ ∀ n, ∀ y ∈ closedBall x s, |k n y| ≤ u n) :
    SuperharmonicOn (fun x ↦ ∑' n, k n x) U := by
  have hk n := (hv n).continuousOn
  constructor
  · intro x hx
    obtain ⟨s, hs0, hsU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
    obtain ⟨u, hu, hku⟩ := hs x s hsU
    exact ((continuousOn_tsum (fun n ↦ (hk n).mono hsU) hu fun n y hy ↦ hku n y hy).continuousAt
      (closedBall_mem_nhds x hs0)).continuousWithinAt
  · intro x hx
    obtain ⟨s, hs0, hsU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
    filter_upwards [Ioo_mem_nhdsGT hs0] with t ht
    have htU : closedBall x t ⊆ U := (closedBall_subset_closedBall ht.2.le).trans hsU
    obtain ⟨u, hu, hku⟩ := hs x t htU
    have hint : ∀ n, IntegrableOn (k n) (ball x t) := fun n ↦
      (((hk n).mono htU).integrableOn_compact (isCompact_closedBall x t)).mono_set
        ball_subset_closedBall
    have hbd : ∀ n, ∫ y in ball x t, ‖k n y‖ ≤ volume.real (ball x t) * u n := fun n ↦ by
      refine (setIntegral_mono_on (hint n).norm (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball fun y hy ↦ hku n y (ball_subset_closedBall hy)).trans (le_of_eq ?_)
      rw [setIntegral_const, smul_eq_mul]
    have hsum : Summable fun n ↦ ∫ y in ball x t, ‖k n y‖ :=
      Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbd (hu.mul_left _)
    have hH := hasSum_integral_of_summable_integral_norm hint hsum
    have hx' : x ∈ closedBall x t := mem_closedBall_self ht.1.le
    rw [setAverage_eq, ← hH.tsum_eq, smul_eq_mul, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (hH.summable.mul_left _)
      (Summable.of_norm_bounded hu fun n ↦ hku n x hx')
    simpa [setAverage_eq, smul_eq_mul] using (hv n).setAverage_ball_le hd ht.1 htU

/-- Dilations of superharmonic functions are superharmonic. -/
theorem SuperharmonicOn.comp_smul (hv : SuperharmonicOn v univ) {R : ℝ} (hR : 0 < R) :
    SuperharmonicOn (fun x ↦ v (R • x)) univ := by
  refine ⟨(continuousOn_univ.1 hv.continuousOn |>.comp (continuous_const_smul R)).continuousOn,
    fun x _ ↦ ?_⟩
  filter_upwards [(tendsto_const_mul_nhdsGT_zero hR).eventually
    (hv.setAverage_le (R • x) (mem_univ _))] with s hs
  refine le_trans (le_of_eq ?_) hs
  have hb : R • ball x s = ball (R • x) (R * s) := by
    rw [_root_.smul_ball hR.ne', Real.norm_of_nonneg hR.le]
  rw [setAverage_eq, setAverage_eq, Measure.setIntegral_comp_smul_of_pos _ _ _ hR, hb,
    ← hb, measureReal_def, measureReal_def, Measure.addHaar_smul, smul_smul]
  congr 1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hR _), mul_inv]
  ring

end PD
