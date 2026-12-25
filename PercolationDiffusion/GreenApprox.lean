/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Green
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Superharmonic functions are limits of Green potentials

A continuous superharmonic function `v` on the unit ball with `0 ≤ v ≤ 1` is a locally uniform
limit of Green potentials of smooth densities `fₙ ≥ 0` with compact support in the ball. This
replaces the Riesz decomposition theorem. The idea: `min(v + ε, K (|x|^(2-d) - 1))` is equal to
`v + ε` on a large ball, extends to a superharmonic function in the whole space and vanishes on the
sphere; its mollifications are Green potentials. Blueprint: `blueprint/M04_Green.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology ContDiff Convolution

namespace PD

variable {d : ℕ} {v w : Space d → ℝ} {r ε : ℝ}

/-- The radial profile `K (|x|^(2-d) - 1)` is harmonic away from the origin. -/
private theorem harmonicOnNhd_profile (hd : 3 ≤ d) (K : ℝ) :
    HarmonicOnNhd (fun x : Space d ↦ K * ((‖x‖ ^ (d - 2))⁻¹ - 1)) {0}ᶜ := by
  have hc := (newtonConst_pos hd).ne'
  have h : (fun x : Space d ↦ K * ((‖x‖ ^ (d - 2))⁻¹ - 1)) =
      (K / newtonConst d) • newtonianKernel d - fun _ ↦ K := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, newtonianKernel_eq hd]
    field_simp
  rw [h]
  intro x hx
  exact ((harmonicOnNhd_newtonianKernel d x hx).const_smul).sub (harmonicAt_const K)

/-- The radial profile decreases with the distance to the origin. -/
private theorem profile_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    (b ^ n)⁻¹ - 1 ≤ (a ^ n)⁻¹ - 1 := by
  gcongr

/-- The truncated function: `v + ε` where it is below `K (|x|^(2-d) - 1)`, for large `K`. It is
superharmonic in the whole space, equal to `v + ε` on `closedBall 0 r`, and equal to a multiple of
`|x|^(2-d) - 1` outside a compact subset of the ball. -/
theorem exists_superharmonicOn_univ (hd : 3 ≤ d) (hv : SuperharmonicOn v (ball 0 1))
    (h0 : ∀ x ∈ ball (0 : Space d) 1, 0 ≤ v x) (h1 : ∀ x ∈ ball (0 : Space d) 1, v x ≤ 1)
    (hr0 : 0 < r) (hr : r < 1) (hε : 0 < ε) :
    ∃ (w : Space d → ℝ) (K s : ℝ), SuperharmonicOn w univ ∧ 0 < K ∧ r < s ∧ s < 1 ∧
      (∀ x ∈ closedBall (0 : Space d) r, w x = v x + ε) ∧
      ∀ x, s ≤ ‖x‖ → w x = K * ((‖x‖ ^ (d - 2))⁻¹ - 1) := by
  obtain ⟨r', hr'⟩ : ∃ r', r' = (1 + r) / 2 := ⟨_, rfl⟩
  have hr'0 : 0 < r' := by linarith
  have hr'1 : r' < 1 := by linarith
  have hφ : 0 < (r' ^ (d - 2))⁻¹ - 1 := by
    have : r' ^ (d - 2) < 1 := pow_lt_one₀ hr'0.le hr'1 (by omega)
    linarith [one_lt_inv_iff₀.2 ⟨pow_pos hr'0 (d - 2), this⟩]
  obtain ⟨K, hK⟩ : ∃ K, K = (2 + ε) / ((r' ^ (d - 2))⁻¹ - 1) := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ div_pos (by linarith) hφ
  have hKr : K * ((r' ^ (d - 2))⁻¹ - 1) = 2 + ε := by rw [hK, div_mul_cancel₀ _ hφ.ne']
  obtain ⟨s, hs, hsε⟩ : ∃ s ∈ Ioo r' 1, K * ((s ^ (d - 2))⁻¹ - 1) < ε := by
    have hc : ContinuousAt (fun s : ℝ ↦ K * ((s ^ (d - 2))⁻¹ - 1)) 1 :=
      continuousAt_const.mul (((continuousAt_id.pow _).inv₀ (by simp)).sub continuousAt_const)
    have h1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), K * ((s ^ (d - 2))⁻¹ - 1) < ε :=
      nhdsWithin_le_nhds (hc.eventually_lt_const (by simpa using hε))
    have h2 : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo r' 1 := Ioo_mem_nhdsLT hr'1
    obtain ⟨s, h3, h4⟩ := (h2.and h1).exists
    exact ⟨s, h3, h4⟩
  set h : Space d → ℝ := fun x ↦ K * ((‖x‖ ^ (d - 2))⁻¹ - 1)
  set w : Space d → ℝ := fun x ↦
    if ‖x‖ ≤ r then v x + ε else if ‖x‖ < 1 then min (v x + ε) (h x) else h x with hw
  have hmono : ∀ {a : ℝ} {x : Space d}, 0 < a → a ≤ ‖x‖ →
      h x ≤ K * ((a ^ (d - 2))⁻¹ - 1) := fun ha hax ↦
    mul_le_mul_of_nonneg_left (profile_le ha hax _) hK0.le
  have hin : EqOn w (fun x ↦ v x + ε) (ball 0 r') := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx
    simp only [hw]
    split_ifs with h3 h4
    · rfl
    · refine min_eq_left ?_
      have hx0 : 0 < ‖x‖ := by linarith
      have : K * ((r' ^ (d - 2))⁻¹ - 1) ≤ h x :=
        mul_le_mul_of_nonneg_left (profile_le hx0 hx.le _) hK0.le
      have := h1 x (by rw [mem_ball_zero_iff]; linarith)
      linarith
    · exact absurd (hx.trans hr'1) h4
  have hout : ∀ x : Space d, s ≤ ‖x‖ → w x = h x := fun x hx ↦ by
    have h3 : ¬‖x‖ ≤ r := by linarith [hs.1]
    simp only [hw, ite_eq_right h3]
    split_ifs with h2
    · refine min_eq_right ?_
      have := hmono (hr'0.trans hs.1) hx
      have := h0 x (by rwa [mem_ball_zero_iff])
      linarith
    · rfl
  have hv' : SuperharmonicOn (fun x ↦ v x + ε) (ball 0 1) := hv.add_const isOpen_ball ε
  have hhs : SuperharmonicOn h {0}ᶜ := (harmonicOnNhd_profile hd K).superharmonicOn
  have hA : SuperharmonicOn w (ball 0 r') :=
    (hv'.mono (ball_subset_ball hr'1.le)).congr isOpen_ball hin
  have hBo : IsOpen {x : Space d | r < ‖x‖ ∧ ‖x‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hB : SuperharmonicOn w {x : Space d | r < ‖x‖ ∧ ‖x‖ < 1} := by
    have h1' : {x : Space d | r < ‖x‖ ∧ ‖x‖ < 1} ⊆ ball 0 1 := fun x hx ↦ by
      rw [mem_ball_zero_iff]; exact hx.2
    have h2' : {x : Space d | r < ‖x‖ ∧ ‖x‖ < 1} ⊆ {0}ᶜ := fun x hx ↦ by
      rw [mem_compl_singleton_iff, ← norm_pos_iff]; exact hr0.trans hx.1
    refine ((hv'.mono h1').min (hhs.mono h2') hBo).congr hBo fun x hx ↦ ?_
    simp only [hw, ite_eq_right (not_le.2 hx.1), ite_eq_left hx.2]
  have hCo : IsOpen {x : Space d | s < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hC : SuperharmonicOn w {x : Space d | s < ‖x‖} := by
    have h2' : {x : Space d | s < ‖x‖} ⊆ {0}ᶜ := fun x (hx : s < ‖x‖) ↦ by
      rw [mem_compl_singleton_iff, ← norm_pos_iff]; linarith [hs.1]
    exact (hhs.mono h2').congr hCo fun x (hx : s < ‖x‖) ↦ hout x hx.le
  have hcover : ball 0 r' ∪ {x : Space d | r < ‖x‖ ∧ ‖x‖ < 1} ∪ {x | s < ‖x‖} = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    simp only [mem_union, mem_ball_zero_iff, mem_ofPred_eq]
    rcases lt_or_ge ‖x‖ r' with h1 | h1
    · exact Or.inl (Or.inl h1)
    rcases lt_or_ge ‖x‖ 1 with h2 | h2
    · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
    · exact Or.inr (hs.2.trans_le h2)
  refine ⟨w, K, s, hcover ▸ (hA.union hB isOpen_ball hBo).union hC (isOpen_ball.union hBo) hCo,
    hK0, by linarith [hs.1], hs.2, fun x hx ↦ ?_, hout⟩
  rw [mem_closedBall_zero_iff] at hx
  exact ite_eq_left hx

/-- The space of positive dimension is nontrivial. -/
private theorem nontrivial_space (hd : d ≠ 0) : Nontrivial (Space d) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-- The Laplacian of a smooth function is smooth. -/
private theorem contDiff_laplacian {g : Space d → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Δ g) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine ContDiff.sum fun i _ ↦ ?_
  have h : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 g) :=
    hg.iteratedFDeriv_right (m := ∞) (i := 2) (by rfl)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Space d) ℝ _).contDiff).comp h

/-- A smooth radial probability density supported in the ball of radius `δ`. -/
private theorem exists_radial_kernel {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : Space d → ℝ, ContDiff ℝ ∞ η ∧ (∀ y, 0 ≤ η y) ∧ (∀ y, δ ≤ ‖y‖ → η y = 0) ∧
      (∀ y z, ‖y‖ = ‖z‖ → η y = η z) ∧ ∫ y, η y = 1 := by
  set η₀ : Space d → ℝ := fun y ↦ expNegInvGlue (δ ^ 2 - ‖y‖ ^ 2) with hη₀
  have hs : ContDiff ℝ ∞ η₀ :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have h0 : ∀ y, 0 ≤ η₀ y := fun y ↦ expNegInvGlue.nonneg _
  have hz : ∀ y : Space d, δ ≤ ‖y‖ → η₀ y = 0 := fun y hy ↦
    expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hδ.le hy 2))
  have hsupp : HasCompactSupport η₀ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space d) δ) fun y hy ↦
      hz y (le_of_lt (by simpa using hy))
  have hpos : 0 < ∫ y, η₀ y :=
    hs.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) hsupp h0
      (expNegInvGlue.pos_of_pos (by simpa using pow_pos hδ 2)).ne'
  refine ⟨fun y ↦ η₀ y / ∫ z, η₀ z, hs.div_const _, fun y ↦ div_nonneg (h0 y) hpos.le,
    fun y hy ↦ by simp only [hz y hy, zero_div], fun y z h ↦ by simp only [hη₀, h], ?_⟩
  rw [integral_div, div_self hpos.ne']

/-- A smooth superharmonic function has nonpositive Laplacian. -/
private theorem laplacian_nonpos_of_superharmonicOn (hd : d ≠ 0) {g : Space d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : SuperharmonicOn g univ) (x : Space d) : Δ g x ≤ 0 := by
  by_contra hx
  rw [not_le] at hx
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1
    ((contDiff_laplacian hg).continuous.continuousAt.eventually_const_lt hx)
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hpos : ∀ y ∈ ball x (ρ / 2), 0 ≤ Δ g y := fun y hy ↦
    le_of_lt (hsub (ball_subset_ball (by linarith) hy))
  obtain ⟨H, hH, hHc, hHg⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (c := x) (r := ρ / 2) hg.continuous.continuousOn
  have hfr : frontier (ball x (ρ / 2)) = sphere x (ρ / 2) := frontier_ball x hρ2.ne'
  have hle := (hs.mono (subset_univ (ball x (ρ / 2)))).le_of_frontier_of_continuousWithinAt hd
    isOpen_ball isBounded_ball hH
    (fun z hz ↦ (hHc z (sphere_subset_closedBall (hfr ▸ hz))).mono ball_subset_closedBall)
    (fun z _ ↦ hg.continuous.continuousWithinAt)
    (fun z hz ↦ (hHg (hfr ▸ hz)).le)
  have hge : ∀ y ∈ ball x (ρ / 2), g y ≤ H y := by
    have hgs : TauCeti.SubharmonicOn g (ball x (ρ / 2)) :=
      (hg.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffOn
        |>.subharmonicOn_of_laplacian_nonneg
        isOpen_ball hpos
    have : NeZero d := ⟨hd⟩
    have := nontrivial_space hd
    refine hgs.le_of_forall_frontier_eventually_le isOpen_ball isBounded_ball
      (w := H) ?_ fun z hz ε hε ↦ ?_
    · exact (HarmonicOnNhd.superharmonicOn hH).subharmonicOn_neg
    · have hz' : z ∈ sphere x (ρ / 2) := hfr ▸ hz
      have hc : ContinuousWithinAt (fun y ↦ g y - H y) (ball x (ρ / 2)) z :=
        hg.continuous.continuousWithinAt.sub
          ((hHc z (sphere_subset_closedBall hz')).mono ball_subset_closedBall)
      have hlt : g z - H z < ε := by rw [hHg hz']; simpa using hε
      filter_upwards [hc.eventually_lt_const hlt] with y hy
      exact (sub_lt_iff_lt_add'.1 hy).le
  have heq : g =ᶠ[𝓝 x] H := by
    filter_upwards [ball_mem_nhds x hρ2] with y hy
    exact le_antisymm (hge y hy) (hle y hy)
  exact hx.ne' ((laplacian_congr_nhds heq).eq_of_nhds.trans
    (hH x (mem_ball_self hρ2)).2.eq_of_nhds)

/-- Mollification: a superharmonic function in the whole space is a locally uniform limit of smooth
functions with nonpositive Laplacian, which are equal to it far from the points where it is not
harmonic. -/
theorem exists_mollification (hd : 3 ≤ d) (hw : SuperharmonicOn w univ) {K s : ℝ} (hs0 : 0 < s)
    (hs : s < 1) (hK : ∀ x, s ≤ ‖x‖ → w x = K * ((‖x‖ ^ (d - 2))⁻¹ - 1)) (hε : 0 < ε) :
    ∃ (g : Space d → ℝ) (t : ℝ), ContDiff ℝ ∞ g ∧ (∀ x, Δ g x ≤ 0) ∧ s ≤ t ∧ t < 1 ∧
      (∀ x, t ≤ ‖x‖ → g x = K * ((‖x‖ ^ (d - 2))⁻¹ - 1)) ∧
      ∀ x ∈ closedBall (0 : Space d) 1, |g x - w x| ≤ ε := by
  have hd0 : d ≠ 0 := by omega
  have := nontrivial_space hd0
  have hwc : Continuous w := continuousOn_univ.1 hw.continuousOn
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_closedBall (0 : Space d) 2).uniformContinuousOn_of_continuous hwc.continuousOn)
    ε hε
  obtain ⟨δ, hδ, hδδ₀, hδs, hδ1⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ δ < s ∧ δ < 1 - s := by
    have h1s : 0 < 1 - s := by linarith
    refine ⟨min δ₀ (min s (1 - s) / 2), lt_min hδ₀ (half_pos (lt_min hs0 h1s)),
      min_le_left _ _, ?_, ?_⟩
    · have := min_le_right δ₀ (min s (1 - s) / 2)
      linarith [min_le_left s (1 - s)]
    · have := min_le_right δ₀ (min s (1 - s) / 2)
      linarith [min_le_right s (1 - s)]
  obtain ⟨η, hηs, hη0, hηz, hηr, hη1⟩ := exists_radial_kernel (d := d) hδ
  have hηc : Continuous η := hηs.continuous
  have hηsupp : HasCompactSupport η :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space d) δ) fun y hy ↦
      hηz y (le_of_lt (by simpa using hy))
  set g : Space d → ℝ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w with hg
  have hg_ball : ∀ z, g z = ∫ y in ball (0 : Space d) δ, η y * w (z + y) := fun z ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hg, convolution_def,
      ← integral_neg_eq_self]
    · congr 1 with y
      rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_neg_eq_add,
        hηr (-y) y (norm_neg y)]
    · intro y hy
      rw [hηz y (by simpa using hy), zero_mul]
  have hηint : ∫ y in ball (0 : Space d) δ, η y = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hη1]
    exact fun y hy ↦ hηz y (by simpa using hy)
  have hint : ∀ {F : Space d → ℝ}, Continuous F → IntegrableOn F (ball (0 : Space d) δ) :=
    fun hF ↦ (hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hint' : ∀ z, IntegrableOn (fun y ↦ η y * w (z + y)) (ball (0 : Space d) δ) := fun z ↦
    hint (hηc.mul (hwc.comp (continuous_const_add z)))
  have hsmooth : ContDiff ℝ ∞ g :=
    hηsupp.contDiff_convolution_left _ hηs hwc.locallyIntegrable
  -- `g` is superharmonic
  have hsuper : SuperharmonicOn g univ := by
    refine ⟨hsmooth.continuous.continuousOn, fun x _ ↦ ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hprod : Integrable (Function.uncurry fun z y ↦ η y * w (z + y))
        ((volume.restrict (ball x ρ)).prod (volume.restrict (ball (0 : Space d) δ))) := by
      rw [Measure.prod_restrict]
      have hc : Continuous fun p : Space d × Space d ↦ η p.2 * w (p.1 + p.2) :=
        (hηc.comp continuous_snd).mul (hwc.comp (continuous_fst.add continuous_snd))
      exact (hc.continuousOn.integrableOn_compact
        ((isCompact_closedBall x ρ).prod (isCompact_closedBall (0 : Space d) δ))).mono_set
        (prod_mono ball_subset_closedBall ball_subset_closedBall)
    have hswap : ∫ z in ball x ρ, g z =
        ∫ y in ball (0 : Space d) δ, η y * ∫ z in ball x ρ, w (z + y) := by
      simp_rw [hg_ball, ← integral_const_mul]
      exact integral_integral_swap hprod
    have hout : IntegrableOn (fun y ↦ η y * ∫ z in ball x ρ, w (z + y))
        (ball (0 : Space d) δ) := by
      simp_rw [← integral_const_mul]
      exact hprod.integral_prod_right
    have hmean : ∀ y, ∫ z in ball x ρ, w (z + y) ≤ volume.real (ball x ρ) * w (x + y) := by
      intro y
      have htr : ∫ z in ball x ρ, w (z + y) = ∫ z in ball (x + y) ρ, w z := by
        rw [← (measurePreserving_add_right volume y).setIntegral_preimage_emb
          (MeasurableEquiv.addRight y).measurableEmbedding w, preimage_add_right_ball,
          add_sub_cancel_right]
      have hvol : volume.real (ball (x + y) ρ) = volume.real (ball x ρ) := by
        rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center,
          Measure.addHaar_ball_center volume x]
      have hle := hw.setAverage_ball_le hd0 (x := x + y) hρ (subset_univ _)
      rw [setAverage_eq, smul_eq_mul, hvol, inv_mul_le_iff₀
        (show 0 < volume.real (ball x ρ) from
          ENNReal.toReal_pos (measure_ball_pos volume _ hρ).ne' measure_ball_lt_top.ne)] at hle
      rwa [htr]
    have hfin : ∫ z in ball x ρ, g z ≤ volume.real (ball x ρ) * g x := by
      rw [hswap, hg_ball x, ← integral_const_mul]
      refine setIntegral_mono_on hout ((hint' x).const_mul _) measurableSet_ball fun y _ ↦ ?_
      calc _ ≤ η y * (volume.real (ball x ρ) * w (x + y)) :=
            mul_le_mul_of_nonneg_left (hmean y) (hη0 y)
        _ = _ := by ring
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀
      (show 0 < volume.real (ball x ρ) from
        ENNReal.toReal_pos (measure_ball_pos volume _ hρ).ne' measure_ball_lt_top.ne)]
    exact hfin
  refine ⟨g, s + δ, hsmooth, laplacian_nonpos_of_superharmonicOn hd0 hsmooth hsuper,
    by linarith, by linarith, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · -- `g` is equal to the profile far from the origin
    set h : Space d → ℝ := fun z ↦ K * ((‖z‖ ^ (d - 2))⁻¹ - 1)
    change g x = h x
    have hfar : ∀ y : Space d, ‖y‖ < δ → s ≤ ‖x + y‖ := fun y hy ↦ by
      have := norm_sub_norm_le x (-y)
      rw [norm_neg, sub_neg_eq_add] at this
      linarith
    have h2 : ∫ y in ball (0 : Space d) δ, η y * h x = h x := by
      rw [integral_mul_const, hηint, one_mul]
    rw [hg_ball x, ← h2, setIntegral_ball_zero_eq_integral_Ioo (μ := volume) (hint' x),
      setIntegral_ball_zero_eq_integral_Ioo (μ := volume)
        (show IntegrableOn (fun y ↦ η y * h x) (ball 0 δ) from hint (hηc.mul continuous_const))]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    congr 1
    have hnorm : ∀ θ : sphere (0 : Space d) 1, ‖ρ • (θ : Space d)‖ = ρ := fun θ ↦ by
      rw [norm_smul, Real.norm_of_nonneg hρ.1.le, norm_eq_of_mem_sphere, mul_one]
    rcases (univ : Set (sphere (0 : Space d) 1)).eq_empty_or_nonempty with he | ⟨θ₀, -⟩
    · have : IsEmpty (sphere (0 : Space d) 1) := univ_eq_empty_iff.1 he
      simp [integral_of_isEmpty]
    have hηθ : ∀ θ : sphere (0 : Space d) 1,
        η (ρ • (θ : Space d)) = η (ρ • (θ₀ : Space d)) := fun θ ↦
      hηr _ _ (by rw [hnorm, hnorm])
    have hwh : ∀ θ : sphere (0 : Space d) 1, w (x + ρ • (θ : Space d)) =
        h (x + ρ • (θ : Space d)) := fun θ ↦ hK _ (hfar _ (by rw [hnorm]; exact hρ.2))
    have hharm : HarmonicOnNhd h (closedBall x ρ) := fun z hz ↦ by
      refine harmonicOnNhd_profile hd K z ?_
      rw [mem_compl_singleton_iff, ← norm_pos_iff]
      rw [mem_closedBall, dist_eq_norm] at hz
      have := norm_sub_norm_le x z
      rw [norm_sub_rev] at this
      linarith [hρ.2]
    simp_rw [hηθ, hwh, integral_const_mul]
    rw [hharm.integral_toSphere_eq hρ.1.le, integral_const]
  · -- `g` is close to `w`
    have h2 : ∫ y in ball (0 : Space d) δ, η y * w x = w x := by
      rw [integral_mul_const, hηint, one_mul]
    have h3 : ∫ y in ball (0 : Space d) δ, η y * ε = ε := by
      rw [integral_mul_const, hηint, one_mul]
    rw [mem_closedBall_zero_iff] at hx
    conv_rhs => rw [← h3]
    have hb : ∀ c : ℝ, IntegrableOn (fun y ↦ η y * c) (ball (0 : Space d) δ) := fun c ↦
      hint (hηc.mul continuous_const)
    rw [hg_ball x, ← h2, ← integral_sub (hint' x) (hb (w x)), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hb ε)
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun y hy ↦ ?_))
    rw [mem_ball_zero_iff] at hy
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hη0 y)]
    refine mul_le_mul_of_nonneg_left ?_ (hη0 y)
    rw [← dist_eq_norm]
    refine huc _ ?_ _ ?_ ?_
    · rw [mem_closedBall_zero_iff]
      linarith [norm_add_le x y]
    · rw [mem_closedBall_zero_iff]; linarith
    · rw [dist_self_add_left]; linarith

/-- A smooth function that is a multiple of `|x|^(2-d) - 1` near and outside the sphere is the
Green potential of minus its Laplacian. -/
theorem eq_greenPotential (hd : 3 ≤ d) {g : Space d → ℝ} (hg : ContDiff ℝ ∞ g) {K t : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (hK : ∀ x, t ≤ ‖x‖ → g x = K * ((‖x‖ ^ (d - 2))⁻¹ - 1)) :
    tsupport (Δ g) ⊆ closedBall 0 t ∧
      ∀ x ∈ closedBall (0 : Space d) 1, g x = ∫ y, ballGreenKernel d x y * -Δ g y := by
  have := nontrivial_space (d := d) (by omega)
  have hsupp : tsupport (Δ g) ⊆ closedBall 0 t := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra hxt
    rw [not_le] at hxt
    have hx0 : x ∈ ({0}ᶜ : Set (Space d)) := by
      rw [mem_compl_singleton_iff, ← norm_pos_iff]; exact ht.trans hxt
    have hev : g =ᶠ[𝓝 x] fun y ↦ K * ((‖y‖ ^ (d - 2))⁻¹ - 1) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxt] with y hy
      exact hK y (le_of_lt hy)
    exact hx ((laplacian_congr_nhds hev).eq_of_nhds.trans
      (harmonicOnNhd_profile hd K x hx0).2.eq_of_nhds)
  refine ⟨hsupp, ?_⟩
  set f : Space d → ℝ := fun y ↦ -Δ g y with hf
  have hfs : ContDiff ℝ 2 f :=
    (contDiff_laplacian hg).neg.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hft : tsupport f ⊆ ball 0 1 := by
    have : tsupport f = tsupport (Δ g) := tsupport_neg (Δ g)
    rw [this]
    exact hsupp.trans (closedBall_subset_ball ht1)
  have hcl : closure (ball (0 : Space d) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have key : EqOn g (fun x ↦ ∫ y, ballGreenKernel d x y * f y) (closure (ball 0 1)) := by
    refine eqOn_closure_of_laplacian_eq_of_eqOn_frontier isOpen_ball isBounded_ball
      (hg.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffOn
      (contDiffOn_integral_ballGreenKernel_mul (k := 2) hfs hft) hg.continuous.continuousOn
      (hcl ▸ continuousOn_integral_ballGreenKernel_mul hfs.continuous hft) (fun x hx ↦ ?_)
      fun x hx ↦ ?_
    · rw [laplacian_integral_ballGreenKernel_mul (by omega) (by omega) hfs hft hx]
      simp [hf]
    · rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
      rw [hK x (by linarith), hx, integral_ballGreenKernel_mul_eq_zero_of_norm_eq_one hx]
      simp
  exact fun x hx ↦ key (hcl ▸ hx)

/-- **A superharmonic function with values in `[0, 1]` is a locally uniform limit of Green
potentials** of smooth nonnegative densities with compact support in the ball. -/
theorem SuperharmonicOn.exists_tendsto_greenPotential (hd : 3 ≤ d)
    (hv : SuperharmonicOn v (ball 0 1)) (h0 : ∀ x ∈ ball (0 : Space d) 1, 0 ≤ v x)
    (h1 : ∀ x ∈ ball (0 : Space d) 1, v x ≤ 1) :
    ∃ f : ℕ → Space d → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧ (∀ n y, 0 ≤ f n y) ∧
      (∀ n, tsupport (f n) ⊆ ball 0 1) ∧
      ∀ r < 1, TendstoUniformlyOn (fun n x ↦ ∫ y, ballGreenKernel d x y * f n y) v atTop
        (closedBall 0 r) := by
  have key (n : ℕ) : ∃ g : Space d → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, Δ g x ≤ 0) ∧
      tsupport (Δ g) ⊆ ball 0 1 ∧
      (∀ x ∈ closedBall (0 : Space d) 1, g x = ∫ y, ballGreenKernel d x y * -Δ g y) ∧
      ∀ x ∈ closedBall (0 : Space d) (1 - 1 / (n + 2)),
        |g x - v x| ≤ 2 * (1 / (n + 1)) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith
    have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hr1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith
    obtain ⟨w, K, s, hw, -, hrs, hs1, hin, hout⟩ := exists_superharmonicOn_univ hd hv h0 h1
      (r := 1 - 1 / (n + 2)) (by linarith) hr1 hε
    have hs0 : 0 < s := by linarith
    obtain ⟨g, t, hg, hΔ, hst, ht1, hgK, hgw⟩ := exists_mollification hd hw hs0 hs1 hout hε
    obtain ⟨hsupp, hrep⟩ := eq_greenPotential hd hg (hs0.trans_le hst) ht1 hgK
    refine ⟨g, hg, hΔ, hsupp.trans (closedBall_subset_ball ht1), hrep, fun x hx ↦ ?_⟩
    have hx1 : x ∈ closedBall (0 : Space d) 1 := closedBall_subset_closedBall hr1.le hx
    have h4 := abs_le.1 (hgw x hx1)
    rw [hin x hx] at h4
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2]
  choose g hg hΔ hsupp hrep happ using key
  refine ⟨fun n y ↦ -Δ (g n) y, fun n ↦ (contDiff_laplacian (hg n)).neg,
    fun n y ↦ neg_nonneg.2 (hΔ n y), fun n ↦ ?_, fun r hr ↦ ?_⟩
  · have : tsupport (fun y ↦ -Δ (g n) y) = tsupport (Δ (g n)) := tsupport_neg (Δ (g n))
    rw [this]
    exact hsupp n
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    have hlim' : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    filter_upwards [hlim.eventually_lt_const hε,
      hlim'.eventually_lt_const (sub_pos.2 hr)] with n hn hn' x hx
    have hrn : r ≤ 1 - 1 / ((n : ℝ) + 2) := by linarith
    have hx' := closedBall_subset_closedBall hrn hx
    have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    rw [← hrep n x (closedBall_subset_closedBall (by linarith) hx'), dist_comm, Real.dist_eq]
    exact (happ n x hx').trans_lt hn

end PD
