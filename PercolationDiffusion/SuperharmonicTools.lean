/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Superharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Superharmonic functions: averages, sums and dilations

The definition of `PD.SuperharmonicOn` asks for the super-mean-value property on small balls only.
Here it is proved for all spheres and balls whose closed ball lies in the open set; it follows that
locally uniformly convergent series of superharmonic functions are superharmonic.
Blueprint: `blueprint/M01_Bridge.md`.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped Topology Pointwise

namespace PD

variable {d : ℕ} {U : Set (Space d)} {v : Space d → ℝ} {x : Space d} {s : ℝ}

/-- The mean of a superharmonic function on a sphere is at most its value at the centre. -/
theorem SuperharmonicOn.integral_sphere_le_of_closedBall (hd : d ≠ 0) (hv : SuperharmonicOn v U)
    (hs : 0 < s) (hU : closedBall x s ⊆ U) :
    ∫ θ : sphere (0 : Space d) 1, v (x + s • (θ : Space d)) ∂volume.toSphere ≤
      (volume : Measure (Space d)).toSphere.real univ * v x := by
  obtain ⟨H, hH, hHc, hHv⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (c := x) (r := s) (hv.continuousOn.mono (sphere_subset_closedBall.trans hU))
  have hfr : frontier (ball x s) = sphere x s := frontier_ball x hs.ne'
  have hle := (hv.mono (ball_subset_closedBall.trans hU)).le_of_frontier_of_continuousWithinAt hd
    isOpen_ball isBounded_ball hH
    (fun z hz ↦ (hHc z (sphere_subset_closedBall (hfr ▸ hz))).mono ball_subset_closedBall)
    (fun z hz ↦ ((hv.continuousOn.mono hU) z (sphere_subset_closedBall (hfr ▸ hz))).mono
      ball_subset_closedBall)
    (fun z hz ↦ (hHv (hfr ▸ hz)).le) x (mem_ball_self hs)
  have hm := hH.integral_toSphere_eq_of_continuousOn (μ := volume) hHc hs
  rw [smul_eq_mul] at hm
  have hsp : ∀ θ : sphere (0 : Space d) 1, H (x + s • (θ : Space d)) = v (x + s • (θ : Space d)) :=
    fun θ ↦ hHv (by simp [norm_smul, abs_of_pos hs])
  simp_rw [hsp] at hm
  rw [hm]
  exact mul_le_mul_of_nonneg_left hle measureReal_nonneg

/-- The average of a superharmonic function on a ball is at most its value at the centre. -/
theorem SuperharmonicOn.setAverage_ball_le (hd : d ≠ 0) (hv : SuperharmonicOn v U) (hs : 0 < s)
    (hU : closedBall x s ⊆ U) : ⨍ y in ball x s, v y ≤ v x := by
  sorry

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
  have ht : Tendsto (fun s : ℝ ↦ R * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ ↦ R * s) (𝓝 0) (𝓝 (R * 0)) := (continuous_const_mul R).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hR hs
  filter_upwards [ht.eventually (hv.setAverage_le (R • x) (mem_univ _))] with s hs
  refine le_trans (le_of_eq ?_) hs
  have hb : R • ball x s = ball (R • x) (R * s) := by
    rw [_root_.smul_ball hR.ne', Real.norm_of_nonneg hR.le]
  rw [setAverage_eq, setAverage_eq, Measure.setIntegral_comp_smul_of_pos _ _ _ hR, hb,
    ← hb, measureReal_def, measureReal_def, Measure.addHaar_smul, smul_smul]
  congr 1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hR _), mul_inv]
  ring

end PD
