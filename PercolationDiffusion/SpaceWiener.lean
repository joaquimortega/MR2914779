/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.LemmaOne
public import PercolationDiffusion.SpaceCubes
public import PercolationDiffusion.SuperharmonicTools
public import PercolationDiffusion.LimitMeasure
public import PercolationDiffusion.GreenApprox
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential

/-!
# The Wiener criterion at infinity

A closed subset `A` of `ℝᵈ` is avoidable if and only if the series (21) is finite. The paper quotes
this from the literature. Blueprint: `blueprint/M11_Space.md`, Part A.

## Implementation notes

* SIMPLIFICATION. The cut-off of the cube `R⁻¹ Q` is `y ↦ cubeCutoff (spaceCorner q) (3 ^ q.1)
  (R • y)`, the cut-off of `Q` composed with the dilation; so the identity
  `R⁻¹ • cube a s = cube (R⁻¹ • a) (R⁻¹ s)` of the blueprint is not needed.
* SIMPLIFICATION. In Claim 2 there is no limit `η → 0`: since the limit measure has no atom at the
  pole `z'`, outer regularity gives an open set around `z'` of small measure.
* SIMPLIFICATION. In the last sum the cut-offs are added, not the measures of the fat cubes: at each
  point only a bounded number of them do not vanish.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology Convolution Pointwise

namespace PD

variable {d : ℕ} {A : Set (Space d)}

/-- An avoidable closed set carries a superharmonic function on `ℝᵈ` with values in `[0, 1]`, equal
to `1` on the set, and with infimum `0`. -/
theorem AvoidableInSpace.exists_superharmonicOn (hA : IsClosed A)
    (h : AvoidableInSpace A) :
    ∃ v : Space d → ℝ, SuperharmonicOn v univ ∧ (∀ x, 0 ≤ v x) ∧ (∀ x, v x ≤ 1) ∧
      (∀ x ∈ A, v x = 1) ∧ ∀ ε > (0 : ℝ), ∃ x, v x < ε := by
  classical
  obtain ⟨x₀, hx₀, hx₀lt⟩ := h
  have hD : (univ : Set (Space d)) \ A = Aᶜ := (compl_eq_univ_sdiff A).symm
  have hopen : IsOpen ((univ : Set (Space d)) \ A) := hD ▸ hA.isOpen_compl
  have hx₀D : x₀ ∈ (univ : Set (Space d)) \ A := ⟨mem_univ _, hx₀⟩
  obtain ⟨u, hu, hux⟩ := exists_isSupersolution_lt hx₀D hx₀lt
  have hw := hu.min_one hopen
  set w : Space d → ℝ := fun x ↦ min (u x) 1
  set v₀ : Space d → ℝ := fun x ↦ if x ∈ A then 1 else w x
  have hvA : ∀ x ∈ A, v₀ x = 1 := fun x hx ↦ ite_eq_left hx
  have hvn : EqOn v₀ w (univ \ A) := fun x hx ↦ ite_eq_right hx.2
  have hv1 : ∀ x, v₀ x ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ A
    · exact (hvA x hx).le
    · simp only [v₀, ite_eq_right hx]; exact min_le_right _ _
  have hv0 : ∀ x, 0 ≤ v₀ x := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [hvA x hx]; exact zero_le_one
    · rw [hvn ⟨mem_univ _, hx⟩]; exact hw.nonneg x ⟨mem_univ _, hx⟩
  have hsw : SuperharmonicOn v₀ (univ \ A) := hw.superharmonicOn.congr hopen hvn
  have hc : Continuous v₀ := by
    refine continuous_iff_continuousAt.2 fun ξ ↦ ?_
    by_cases hξ : ξ ∈ A
    · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · rw [hvA ξ hξ] at ha
        have := eventually_nhdsWithin_iff.1 (hw.boundary ξ hξ ((1 - a) / 2) (by linarith))
        filter_upwards [this] with z hz
        by_cases hzA : z ∈ A
        · rwa [hvA z hzA]
        · rw [hvn ⟨mem_univ _, hzA⟩]; linarith [hz ⟨mem_univ _, hzA⟩]
      · rw [hvA ξ hξ] at ha
        exact Eventually.of_forall fun z ↦ (hv1 z).trans_lt ha
    · exact hsw.continuousOn.continuousAt (hopen.mem_nhds ⟨mem_univ _, hξ⟩)
  have hsv : SuperharmonicOn v₀ univ := by
    refine ⟨hc.continuousOn, fun ξ _ ↦ ?_⟩
    by_cases hξ : ξ ∈ A
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hvA ξ hξ]
      have hi : IntegrableOn v₀ (ball ξ t) :=
        (hc.continuousOn.integrableOn_compact (isCompact_closedBall ξ t)).mono_set
          ball_subset_closedBall
      have hpos := (measure_ball_pos volume ξ ht).ne'
      calc ⨍ y in ball ξ t, v₀ y ≤ ⨍ _ in ball ξ t, (1 : ℝ) := by
            rw [setAverage_eq, setAverage_eq]
            exact smul_le_smul_of_nonneg_left (setIntegral_mono_on hi
              (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun z _ ↦ hv1 z)
              (inv_nonneg.2 measureReal_nonneg)
        _ = 1 := setAverage_const hpos measure_ball_lt_top.ne 1
    · exact hsw.setAverage_le ξ ⟨mem_univ _, hξ⟩
  set m : ℝ := sInf (range v₀) with hm
  have hbdd : BddBelow (range v₀) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hv0 x⟩
  have hmle : ∀ x, m ≤ v₀ x := fun x ↦ csInf_le hbdd (mem_range_self x)
  have hm1 : m < 1 := by
    refine (hmle x₀).trans_lt ?_
    rw [hvn hx₀D]
    exact min_lt_of_left_lt hux
  have h1m : 0 < 1 - m := by linarith
  refine ⟨fun x ↦ (1 - m)⁻¹ * (v₀ x + -m),
    (hsv.add_const isOpen_univ (-m)).const_mul (inv_nonneg.2 h1m.le), fun x ↦ ?_, fun x ↦ ?_,
    fun x hx ↦ ?_, fun ε hε ↦ ?_⟩
  · exact mul_nonneg (inv_nonneg.2 h1m.le) (by linarith [hmle x])
  · rw [inv_mul_le_one₀ h1m]; linarith [hv1 x]
  · simp only [hvA x hx, ← sub_eq_add_neg, inv_mul_cancel₀ h1m.ne']
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (range_nonempty v₀)
      (show sInf (range v₀) < m + ε * (1 - m) from
        hm ▸ lt_add_of_pos_right _ (mul_pos hε h1m))
    refine ⟨x, ?_⟩
    rw [inv_mul_lt_iff₀ h1m]
    linarith [mul_comm ε (1 - m)]

/-- A superharmonic function with infimum at most `0` is small at some point of every large
shell. -/
theorem SuperharmonicOn.exists_shell_lt (hd : d ≠ 0) {v : Space d → ℝ}
    (hv : SuperharmonicOn v univ) (hinf : ∀ ε > (0 : ℝ), ∃ x, v x < ε) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ x : Space d, R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R ∧ v x < ε := by
  obtain ⟨x₁, hx₁⟩ := hinf ε hε
  refine ⟨‖x₁‖ + 1, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith [norm_nonneg x₁]
  by_contra! hcon
  have hle := SuperharmonicOn.le_of_frontier (h := fun _ ↦ ε) (U := ball (0 : Space d) R) hd
    isOpen_ball isBounded_ball (hv.mono (subset_univ _))
    (fun x _ ↦ harmonicAt_const ε) fun z hz δ hδ ↦ by
      rw [frontier_ball _ hR0.ne', mem_sphere_zero_iff_norm] at hz
      have h1 : ε ≤ v z := hcon z hz.ge (by linarith)
      have h2 : ContinuousAt v z := hv.continuousOn.continuousAt univ_mem
      filter_upwards [nhdsWithin_le_nhds (h2.eventually (eventually_gt_nhds
        (show v z - δ < v z by linarith)))] with y hy
      linarith
  exact hx₁.not_ge (hle x₁ (mem_ball_zero_iff.2 (by linarith)))

/-- The Newtonian potential of a smooth nonnegative density with compact support is a continuous
superharmonic function on `ℝᵈ` that tends to `0` at infinity. -/
theorem newtonianPotential_properties (hd : 3 ≤ d) {g : Space d → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : ∀ y, 0 ≤ g y) (hc : HasCompactSupport g) :
    SuperharmonicOn (fun x ↦ ∫ y, newtonianKernel d (x - y) * g y) univ ∧
      (∀ x, 0 ≤ ∫ y, newtonianKernel d (x - y) * g y) ∧
      Tendsto (fun x ↦ ∫ y, newtonianKernel d (x - y) * g y) (Bornology.cobounded (Space d))
        (𝓝 0) := by
  have e : (fun x ↦ ∫ y, newtonianKernel d (x - y) * g y) = newtonianKernel d ⋆ g := by
    funext x
    simpa only [smul_eq_mul] using (convolution_lsmul_swap (𝕜 := ℝ) (μ := volume)
      (f := newtonianKernel d) (g := g) (x := x)).symm
  have hC : ContDiff ℝ 2 (newtonianKernel d ⋆ g) :=
    contDiff_newtonianKernel_convolution (k := 2) hg hc
  have hL : Δ (newtonianKernel d ⋆ g) = -g :=
    laplacian_newtonianKernel_convolution (by omega) (by omega) hg hc
  refine ⟨⟨(e ▸ hC.continuous).continuousOn, fun x _ ↦ ?_⟩,
    fun x ↦ integral_nonneg fun y ↦ ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hn : ContDiff ℝ 2 (-(newtonianKernel d ⋆ g)) := hC.neg
    have := le_setAverage_ball_of_laplacian_nonneg (μ := volume) (x₀ := x) (R := s)
      hn.contDiffOn hn.continuous.continuousOn (fun y _ ↦ by
        rw [laplacian_neg, hL]; simpa using hg0 y) hs
    rw [show (⨍ y in ball x s, (-(newtonianKernel d ⋆ g)) y) =
      -⨍ y in ball x s, (newtonianKernel d ⋆ g) y from integral_neg _] at this
    have e' := fun z ↦ congrFun e z
    simp only [e']
    simpa using this
  · refine mul_nonneg ?_ (hg0 y)
    rw [newtonianKernel_eq hd]
    exact mul_nonneg (newtonConst_pos hd).le (by positivity)
  · rw [e, Metric.cobounded_eq_cocompact]
    exact tendsto_newtonianKernel_convolution_cocompact hd hc

/-- The Newtonian potential of a smooth density with compact support, with the kernel
`|x - y|^(2-d)` of the capacity. -/
private theorem exists_potential_function (hd : 3 ≤ d) {g : Space d → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : ∀ y, 0 ≤ g y) (hc : HasCompactSupport g) :
    ∃ p : Space d → ℝ, SuperharmonicOn p univ ∧ (∀ x, 0 ≤ p x) ∧
      Tendsto p (Bornology.cobounded (Space d)) (𝓝 0) ∧
      (∀ x, p x = ∫ y, (‖x - y‖ ^ (d - 2))⁻¹ * g y) ∧
      ∀ x, potential (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x =
        ENNReal.ofReal (p x) := by
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hcd := newtonConst_pos hd
  have hcomm : ∀ x y : Space d, newtonianKernel d (x - y) =
      newtonConst d * (‖x - y‖ ^ (d - 2))⁻¹ := fun x y ↦ newtonianKernel_eq hd _
  have hint : ∀ x, Integrable fun y ↦ (‖x - y‖ ^ (d - 2))⁻¹ * g y := by
    intro x
    have h := (locallyIntegrable_newtonianKernel d).integrable_smul_right_of_hasCompactSupport
      (g := fun z ↦ g (z + x)) (hg.continuous.comp (continuous_add_const x))
      (hc.comp_homeomorph (Homeomorph.addRight x))
    have h2 := (h.comp_sub_right x).const_mul (newtonConst d)⁻¹
    refine h2.congr (ae_of_all _ fun y ↦ ?_)
    simp only [smul_eq_mul, sub_add_cancel]
    rw [newtonianKernel_eq hd, norm_sub_rev y x]
    field_simp
  have he : (fun x ↦ ∫ y, (‖x - y‖ ^ (d - 2))⁻¹ * g y) =
      fun x ↦ (newtonConst d)⁻¹ * ∫ y, newtonianKernel d (x - y) * g y := by
    funext x
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [hcomm]
    field_simp
  obtain ⟨h1, -, h3⟩ := newtonianPotential_properties hd hg hg0 hc
  refine ⟨fun x ↦ ∫ y, (‖x - y‖ ^ (d - 2))⁻¹ * g y, ?_, fun x ↦ ?_, ?_, fun _ ↦ rfl, fun x ↦ ?_⟩
  · rw [he]; exact h1.const_mul (inv_nonneg.2 hcd.le)
  · exact integral_nonneg fun y ↦ mul_nonneg (by positivity) (hg0 y)
  · rw [he]; simpa using h3.const_mul (newtonConst d)⁻¹
  · have hk : Measurable fun y : Space d ↦ (edist x y ^ (d - 2))⁻¹ :=
      ((measurable_const.edist measurable_id).pow_const _).inv
    rw [potential, lintegral_withDensity_eq_lintegral_mul _
      hg.continuous.measurable.ennreal_ofReal hk, ofReal_integral_eq_lintegral_ofReal (hint x)
      (ae_of_all _ fun y ↦ mul_nonneg (by positivity) (hg0 y))]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) x)] with y hy
    have hxy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hy h.symm)
    rw [Pi.mul_apply, mul_comm, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hxy.le, edist_dist,
      dist_eq_norm]

/-- Far from the support of the density, the potential near the origin is at most a multiple of
the potential at the origin. -/
private theorem potential_le_two_pow_mul {g : Space d → ℝ} (hg : Continuous g)
    (hg0 : ∀ y, 0 ≤ g y) (hc : HasCompactSupport g) {r : ℝ} (hr : 0 < r)
    (hfar : ∀ y, g y ≠ 0 → r / 4 ≤ ‖y‖) {x : Space d} (hx : 8 * ‖x‖ ≤ r) :
    ∫ y, (‖x - y‖ ^ (d - 2))⁻¹ * g y ≤
      2 ^ (d - 2) * ∫ y, (‖(0 : Space d) - y‖ ^ (d - 2))⁻¹ * g y := by
  have h3 : 0 < r / 4 := by positivity
  have hint : Integrable fun y ↦ (‖(0 : Space d) - y‖ ^ (d - 2))⁻¹ * g y := by
    refine ((hg.integrable_of_hasCompactSupport hc).const_mul ((r / 4) ^ (d - 2))⁻¹).mono' ?_
      (ae_of_all _ fun y ↦ ?_)
    · exact ((((measurable_const.sub measurable_id).norm.pow_const _).inv).mul
        hg.measurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hg0 y))]
      by_cases hy : g y = 0
      · simp [hy]
      simp only [zero_sub, norm_neg]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos h3 _) (pow_le_pow_left₀ h3.le (hfar y hy) _)) (hg0 y)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ mul_nonneg (by positivity) (hg0 y))
    (hint.const_mul _) (ae_of_all _ fun y ↦ ?_)
  by_cases hy : g y = 0
  · simp [hy]
  have h1 := hfar y hy
  have h2 : 0 < ‖y‖ := h3.trans_le h1
  have h4 : ‖y‖ / 2 ≤ ‖x - y‖ := by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    linarith
  have h5 : (‖x - y‖ ^ (d - 2))⁻¹ ≤ 2 ^ (d - 2) * (‖y‖ ^ (d - 2))⁻¹ := by
    calc (‖x - y‖ ^ (d - 2))⁻¹ ≤ ((‖y‖ / 2) ^ (d - 2))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h4 _)
      _ = _ := by rw [div_pow, inv_div, div_eq_mul_inv]
  simp only [zero_sub, norm_neg, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h5 (hg0 y)

/-- The first half of the criterion. -/
theorem avoidableInSpace_of_wienerSeries (hd : 3 ≤ d) (hA : IsClosed A)
    (h : wienerSeriesAtInfinity A ≠ ∞) : AvoidableInSpace A := by
  classical
  set m : ℕ := d - 2
  obtain ⟨C, -, hden⟩ := exists_density_of_capacity_lt hd
  obtain ⟨ε, hε, hεs⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero
    (ℕ × {m : Fin d → Fin 3 // m ≠ 1})
  set s : ℕ × {m : Fin d → Fin 3 // m ≠ 1} → ℝ := fun q ↦ 3 ^ q.1
  have hs0 : ∀ q, 0 < s q := fun q ↦ by positivity
  set E : ℕ × {m : Fin d → Fin 3 // m ≠ 1} → Set (Space d) :=
    fun q ↦ A ∩ cube (spaceCorner q) (s q)
  have hEc : ∀ q, IsCompact (E q) := fun q ↦ (isCompact_cube _ _).inter_left hA
  have hEfin : ∀ q, capacity (E q) ≠ ∞ := fun q ↦
    (capacity_lt_top hd (hEc q).isBounded).ne
  set t : ℕ × {m : Fin d → Fin 3 // m ≠ 1} → ℝ≥0 :=
    fun q ↦ (capacity (E q)).toNNReal + ε q * (s q).toNNReal ^ m
  have ht : ∀ q, capacity (E q) < t q := by
    intro q
    have h1 : 0 < ε q * (s q).toNNReal ^ m :=
      mul_pos (hε q) (pow_pos (Real.toNNReal_pos.2 (hs0 q)) _)
    calc capacity (E q) = ((capacity (E q)).toNNReal : ℝ≥0∞) :=
          (ENNReal.coe_toNNReal (hEfin q)).symm
      _ < t q := ENNReal.coe_lt_coe.2 (lt_add_of_pos_right _ h1)
  choose g hg hg0 hgs hgm hgp using fun q ↦
    hden (spaceCorner q) (s q) (E q) (t q) (hs0 q) inter_subset_right (hEc q) (ht q)
  have hcompact : ∀ {f : Space d → ℝ} {b : Space d} {r : ℝ}, tsupport f ⊆ fatCube b r →
      HasCompactSupport f := fun hf ↦
    ((isCompact_cube _ _).cthickening).of_isClosed_subset (isClosed_tsupport _) hf
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  choose p hps hp0 hpt hpi hpp using fun q ↦
    exists_potential_function hd ((hg q).of_le h2) (hg0 q) (hcompact (hgs q))
  -- the central cube
  set E₀ : Set (Space d) := A ∩ centralCube d
  have hE₀c : IsCompact E₀ := (isCompact_cube _ _).inter_left hA
  have hE₀ : capacity E₀ < ((capacity E₀).toNNReal + 1 : ℝ≥0) := by
    have h1 := (capacity_lt_top hd hE₀c.isBounded).ne
    calc capacity E₀ = ((capacity E₀).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal h1).symm
      _ < _ := ENNReal.coe_lt_coe.2 (lt_add_of_pos_right _ one_pos)
  obtain ⟨g₀, hg₀, hg₀0, hg₀s, -, hg₀p⟩ :=
    hden _ 1 E₀ _ one_pos inter_subset_right hE₀c hE₀
  obtain ⟨p₀, hp₀s, hp₀0, hp₀t, -, hp₀p⟩ :=
    exists_potential_function hd (hg₀.of_le h2) hg₀0 (hcompact hg₀s)
  -- the values of the potentials
  have hfar : ∀ q y, g q y ≠ 0 → s q / 4 ≤ ‖y‖ := fun q y hy ↦
    (norm_bounds_of_mem_fatCube (hgs q (subset_tsupport _ hy))).1
  have hgi : ∀ q, Integrable (g q) := fun q ↦
    (hg q).continuous.integrable_of_hasCompactSupport (hcompact (hgs q))
  have hint0 : ∀ q, ∫ y, g q y ≤ C * t q := by
    intro q
    have h1 := ofReal_integral_eq_lintegral_ofReal (hgi q) (ae_of_all _ (hg0 q))
    have h3 := h1 ▸ hgm q
    rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have hp00 : ∀ q, p q 0 ≤ ((s q / 4) ^ m)⁻¹ * ∫ y, g q y := by
    intro q
    rw [hpi q, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ mul_nonneg (by positivity) (hg0 q y))
      ((hgi q).const_mul _) (ae_of_all _ fun y ↦ ?_)
    by_cases hy : g q y = 0
    · simp [hy]
    have h1 := hfar q y hy
    have h3 : 0 < s q / 4 := by have := hs0 q; positivity
    simp only [zero_sub, norm_neg]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (pow_pos h3 _) (pow_le_pow_left₀ h3.le h1 _)) (hg0 q y)
  have hsum0 : Summable fun q ↦ p q 0 := by
    set w : ℕ × {m : Fin d → Fin 3 // m ≠ 1} → ℝ :=
      fun q ↦ (s q ^ m)⁻¹ * (capacity (E q)).toReal
    have hw : Summable w := by
      have h1 : ∑' q, ENNReal.ofReal ((s q ^ m)⁻¹) * capacity (E q) ≠ ∞ := h
      refine (ENNReal.summable_toReal h1).congr fun q ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal]
      have := hs0 q
      positivity
    have hε' : Summable fun q ↦ (ε q : ℝ) :=
      NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1
        (hεs.trans ENNReal.one_lt_top).ne)
    refine Summable.of_nonneg_of_le (fun q ↦ hp0 q 0) (fun q ↦ ?_)
      ((hw.add hε').mul_left ((4 : ℝ) ^ m * (C : ℝ)))
    have h1 := hs0 q
    have e : ((s q / 4) ^ m)⁻¹ * (C * t q) = 4 ^ m * C * (w q + ε q) := by
      have e1 : (t q : ℝ) = (capacity (E q)).toReal + ε q * s q ^ m := by
        simp only [t, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
          Real.coe_toNNReal _ h1.le, ENNReal.coe_toNNReal_eq_toReal]
      rw [e1, div_pow]
      simp only [w]
      field_simp
    exact (hp00 q).trans <| e ▸ mul_le_mul_of_nonneg_left (hint0 q) (by positivity)
  have hfarx : ∀ q x, 8 * ‖x‖ ≤ s q → p q x ≤ 2 ^ m * p q 0 := by
    intro q x hx
    rw [hpi q, hpi q]
    exact potential_le_two_pow_mul (hg q).continuous (hg0 q) (hcompact (hgs q)) (hs0 q)
      (hfar q) hx
  have hbound : ∀ (x : Space d) (r : ℝ), ∃ u : ℕ × {m : Fin d → Fin 3 // m ≠ 1} → ℝ,
      Summable u ∧ ∀ q, ∀ y ∈ closedBall x r, |p q y| ≤ u q := by
    intro x r
    set ρ : ℝ := max (‖x‖ + r) 1
    have hM : ∀ q, ∃ M : ℝ, ∀ y ∈ closedBall x r, p q y ≤ M := by
      intro q
      obtain ⟨M, hM⟩ := (isCompact_closedBall x r).bddAbove_image
        ((hps q).continuousOn.mono (subset_univ _))
      exact ⟨M, fun y hy ↦ hM (mem_image_of_mem _ hy)⟩
    choose M hM using hM
    obtain ⟨n, hn⟩ := exists_encard_side_le d (8 * ρ)⁻¹ 1 (by positivity)
    have hF : {q : ℕ × {m : Fin d → Fin 3 // m ≠ 1} | s q < 8 * ρ}.Finite := by
      refine finite_of_encard_le_coe ((encard_le_encard fun q hq ↦ ?_).trans
        (hn (8 * ρ) (by positivity)))
      refine ⟨?_, by rw [one_mul]; exact (show s q < 8 * ρ from hq).le⟩
      rw [inv_mul_cancel₀ (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have hsum2 : Summable fun q ↦ if s q < 8 * ρ then M q else 0 := by
      refine summable_of_ne_finset_zero (s := hF.toFinset) fun q hq ↦ ?_
      exact ite_eq_right (by simpa using hq)
    refine ⟨_, (hsum0.mul_left (2 ^ m)).add hsum2, fun q y hy ↦ ?_⟩
    rw [abs_of_nonneg (hp0 q y)]
    have h0 : 0 ≤ 2 ^ m * p q 0 := mul_nonneg (by positivity) (hp0 q 0)
    by_cases hq : s q < 8 * ρ
    · rw [ite_eq_left hq]
      exact (hM q y hy).trans (le_add_of_nonneg_left h0)
    · rw [ite_eq_right hq, add_zero]
      refine hfarx q y (le_trans ?_ (not_lt.1 hq))
      have h1 : ‖y‖ ≤ ‖x‖ + r := by
        rw [mem_closedBall, dist_eq_norm] at hy
        have := norm_le_norm_add_norm_sub' y x
        linarith
      linarith [le_max_left (‖x‖ + r) 1]
  have hd0 : d ≠ 0 := by omega
  have hsuper : SuperharmonicOn (fun x ↦ ∑' q, p q x) univ :=
    superharmonicOn_tsum isOpen_univ hd0 hps fun x r _ ↦ hbound x r
  have hsx : ∀ x, Summable fun q ↦ p q x := by
    intro x
    obtain ⟨u, hu, hpu⟩ := hbound x 0
    exact Summable.of_norm_bounded hu fun q ↦ hpu q x (mem_closedBall_self le_rfl)
  set v : Space d → ℝ := fun x ↦ p₀ x + ∑' q, p q x
  have hv : SuperharmonicOn v univ := hp₀s.add hsuper isOpen_univ
  have hv0 : ∀ x, 0 ≤ v x := fun x ↦ add_nonneg (hp₀0 x) (tsum_nonneg fun q ↦ hp0 q x)
  have hvA : ∀ x ∈ A, 1 ≤ v x := by
    intro x hx
    have hcov : x ∈ centralCube d ∪ ⋃ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
        cube (spaceCorner q) (3 ^ q.1) := by rw [centralCube_union_iUnion]; exact mem_univ x
    have key : ∀ {μ : Measure (Space d)} {a : ℝ}, 0 ≤ a → 1 ≤ potential μ x →
        potential μ x = ENNReal.ofReal a → 1 ≤ a := by
      intro μ a _ h1 h2
      rw [h2] at h1
      exact ENNReal.one_le_ofReal.1 h1
    rcases hcov with h0 | h0
    · have h1 := key (hp₀0 x) (hg₀p x ⟨hx, h0⟩) (hp₀p x)
      exact h1.trans (le_add_of_nonneg_right (tsum_nonneg fun q ↦ hp0 q x))
    · obtain ⟨q, hq⟩ := mem_iUnion.1 h0
      have h1 := key (hp0 q x) (hgp q x ⟨hx, hq⟩) (hpp q x)
      exact h1.trans (((hsx x).le_tsum q fun j _ ↦ hp0 j x).trans
        (le_add_of_nonneg_left (hp₀0 x)))
  obtain ⟨F, hF⟩ : ∃ F : Finset (ℕ × {m : Fin d → Fin 3 // m ≠ 1}),
      ∑' q : {q // q ∉ F}, p q 0 < 1 / 4 :=
    ((tendsto_tsum_compl_atTop_zero fun q ↦ p q 0).eventually
      (eventually_lt_nhds (by norm_num))).exists
  have hfin : Tendsto (fun x ↦ p₀ x + ∑ q ∈ F, p q x) (Bornology.cobounded (Space d)) (𝓝 0) := by
    simpa using hp₀t.add (tendsto_finsetSum F fun q _ ↦ hpt q)
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := Space d)).eventually_iff.1
    (hfin.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  obtain ⟨x, hx, htail⟩ := exists_mem_sphere_forall_sum_le (ι := {q // q ∉ F}) hd0
    (k := fun q x ↦ p q x) (fun q ↦ hps q) (fun q x ↦ hp0 q x) (hsum0.subtype _)
    (T := max R 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hxR : p₀ x + ∑ q ∈ F, p q x < 1 / 4 := by
    refine hR (show R ≤ ‖x‖ from ?_)
    rw [mem_sphere_zero_iff_norm.1 hx]
    exact le_max_left _ _
  have hxt : ∑' q : {q // q ∉ F}, p q x < 1 / 4 :=
    lt_of_le_of_lt (Real.tsum_le_of_sum_le (fun q ↦ hp0 _ x) htail) hF
  have hvx : v x < 1 := by
    have h1 := ((hsx x).sum_add_tsum_subtype_compl F).symm
    have : v x = (p₀ x + ∑ q ∈ F, p q x) + ∑' q : {q // q ∉ F}, p q x := by
      simp only [v]; rw [h1, add_assoc]
    linarith
  have hxA : x ∉ A := fun h ↦ (hvA x h).not_gt hvx
  have hsup : IsSupersolution univ A v := by
    refine ⟨⟨hv.continuousOn.mono (subset_univ _), fun y _ ↦ hv.setAverage_le y (mem_univ _)⟩,
      fun y _ ↦ hv0 y, fun ξ hξ δ hδ ↦ ?_⟩
    have hc : ContinuousAt v ξ := hv.continuousOn.continuousAt univ_mem
    exact nhdsWithin_le_nhds (hc.eventually (eventually_ge_nhds (by linarith [hvA ξ hξ])))
  exact ⟨x, hxA, (harmonicMeasure_le hsup ⟨mem_univ _, hxA⟩).trans_lt hvx⟩

/-- **Claim 1.** The quotient kernels with two poles in the ball of radius `1 / 2` are comparable
away from the poles. -/
private theorem exists_quotientKernel_le_mul (hd : 3 ≤ d) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x x' y : Space d) (ℓ : ℝ), ‖x‖ ≤ 1 / 2 → ‖x'‖ ≤ 1 / 2 → 0 < ℓ →
      dist x x' ≤ H * ℓ → ℓ / 8 ≤ dist x y → ‖y‖ ≤ 1 → y ≠ x' →
        quotientKernel d x y ≤ C * quotientKernel d x' y := by
  obtain ⟨C₀, hC₀, hup⟩ := exists_quotientKernel_le hd
  obtain ⟨c₁, hc₁, hlow⟩ := exists_le_quotientKernel hd
  obtain ⟨c₂, hc₂, hnewt⟩ := exists_mul_newtonianKernel_le hd (κ := 5) (by norm_num)
  have hcd := newtonConst_pos hd
  set A : ℝ := 4 * newtonConst d * (1 + 8 * H) ^ (d - 2) / c₂
  set B : ℝ := C₀ * 4 ^ d / c₁
  refine ⟨max A B, lt_max_of_lt_left (by positivity),
    fun x x' y ℓ hx hx' hℓ hxx' hxy hy hyx' ↦ ?_⟩
  have hx1 : ‖x‖ < 1 := by linarith
  have hx'1 : ‖x'‖ < 1 := by linarith
  have hxyne : x ≠ y := dist_pos.1 (lt_of_lt_of_le (by positivity) hxy)
  have hK' : 0 ≤ quotientKernel d x' y := quotientKernel_nonneg hd hx'1 hyx'.symm
  have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxyne)
  have hn' : 0 < ‖x' - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx'.symm)
  have htri : ‖x' - y‖ ≤ (1 + 8 * H) * ‖x - y‖ := by
    have h1 := dist_triangle x' x y
    rw [dist_comm x' x] at h1
    simp only [← dist_eq_norm]
    have h2 : H * ℓ ≤ H * (8 * dist x y) := mul_le_mul_of_nonneg_left (by linarith) hH
    linarith
  rcases le_or_gt ‖y‖ (3 / 4) with h34 | h34
  · have hy1 : ‖y‖ < 1 := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left A B) hK')
    have h5 : ‖x' - y‖ ≤ 5 / 4 := (norm_sub_le _ _).trans (by linarith)
    have hG := hnewt x' y hx'1 hy1 hyx'.symm (by linarith) (by linarith)
    have hGK : ballGreenKernel d x' y ≤ quotientKernel d x' y := by
      rw [quotientKernel, ite_eq_left hy1]
      exact le_div_self (ballGreenKernel_pos (by omega) hx'1 hy1 hyx').le (by linarith)
        (by linarith [norm_nonneg y])
    have hKN : quotientKernel d x y ≤ 4 * (newtonConst d * (‖x - y‖ ^ (d - 2))⁻¹) := by
      rw [quotientKernel, ite_eq_left hy1, div_le_iff₀ (by linarith)]
      have h1 := ballGreenKernel_le_newtonianKernel_sub (by omega : d ≠ 1) x y
      rw [newtonianKernel_eq hd, norm_sub_rev] at h1
      refine h1.trans ?_
      have h0 : 0 ≤ newtonConst d * (‖x - y‖ ^ (d - 2))⁻¹ := by positivity
      nlinarith
    have hpow : (‖x - y‖ ^ (d - 2))⁻¹ ≤
        (1 + 8 * H) ^ (d - 2) * (‖x' - y‖ ^ (d - 2))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hn' _), inv_mul_le_iff₀ (pow_pos hn _),
        ← mul_pow, mul_comm ‖x - y‖]
      exact pow_le_pow_left₀ hn'.le htri _
    calc quotientKernel d x y
        ≤ 4 * (newtonConst d * ((1 + 8 * H) ^ (d - 2) * (‖x' - y‖ ^ (d - 2))⁻¹)) :=
          hKN.trans (by gcongr)
      _ = A * (c₂ * (‖x' - y‖ ^ (d - 2))⁻¹) := by
          simp only [A]; field_simp
      _ ≤ A * quotientKernel d x' y :=
          mul_le_mul_of_nonneg_left (hG.trans hGK) (by positivity)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right A B) hK')
    have h4 : 1 / 4 ≤ ‖x - y‖ := by
      have := norm_sub_norm_le y x
      rw [norm_sub_rev] at this
      linarith
    calc quotientKernel d x y ≤ C₀ * ((1 - ‖x‖) / ‖x - y‖ ^ d) := hup x y hx1 hxyne
      _ ≤ C₀ * (1 / (1 / 4) ^ d) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₀.le
          exact div_le_div₀ zero_le_one (by linarith [norm_nonneg x]) (by positivity)
            (pow_le_pow_left₀ (by norm_num) h4 _)
      _ = B * c₁ := by
          simp only [B]; rw [div_pow, one_pow, one_div_one_div]; field_simp
      _ ≤ B * quotientKernel d x' y :=
          mul_le_mul_of_nonneg_left (hlow x' y hx' h34.le hy) (by positivity)

/-- A cut-off which is `0` near `c` and `1` at distance at least `η` from `c`. -/
private def bump (c : Space d) (η : ℝ) (y : Space d) : ℝ := max 0 (min 1 (2 * dist y c / η - 1))

private theorem continuous_bump (c : Space d) (η : ℝ) : Continuous (bump c η) := by
  unfold bump; fun_prop

private theorem bump_nonneg (c : Space d) (η : ℝ) (y : Space d) : 0 ≤ bump c η y :=
  le_max_left _ _

private theorem bump_le_one (c : Space d) (η : ℝ) (y : Space d) : bump c η y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem bump_eventually_eq_zero (c : Space d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 c, bump c η y = 0 := by
  filter_upwards [ball_mem_nhds c (half_pos hη)] with y hy
  rw [mem_ball] at hy
  refine max_eq_left (min_le_of_right_le ?_)
  rw [sub_nonpos, div_le_one hη]
  linarith

private theorem bump_eq_one {c y : Space d} {η : ℝ} (hη : 0 < η) (h : η ≤ dist y c) :
    bump c η y = 1 := by
  have : 1 ≤ 2 * dist y c / η - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith
  rw [bump, min_eq_left this, max_eq_right zero_le_one]

/-- A multiple of the quotient kernel by a cut-off which vanishes near the pole is continuous on
the closed ball. -/
private theorem continuousOn_cut_mul_kernel (hd : 3 ≤ d) {ψ : Space d → ℝ} (hψ : Continuous ψ)
    {x : Space d} (hx : ‖x‖ < 1) (h : ∀ᶠ y in 𝓝 x, ψ y = 0) :
    ContinuousOn (fun y ↦ ψ y * quotientKernel d x y) (closedBall 0 1) := by
  intro y hy
  by_cases hxy : y = x
  · subst hxy
    have h0 : (fun z ↦ ψ z * quotientKernel d y z) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [h] with z hz
      simp [hz]
    exact (continuousAt_const.congr h0.symm).continuousWithinAt
  refine hψ.continuousWithinAt.mul ?_
  have hK : ContinuousWithinAt (fun z ↦ quotientKernel d x z) (closedBall 0 1 ∩ {x}ᶜ) y := by
    refine ((continuousOn_quotientKernel hd) (x, y)
      ⟨hx, mem_closedBall_zero_iff.1 hy, Ne.symm hxy⟩).comp
      (continuousWithinAt_const.prodMk continuousWithinAt_id) fun z hz ↦ ?_
    exact ⟨hx, mem_closedBall_zero_iff.1 hz.1, Ne.symm hz.2⟩
  exact (continuousWithinAt_inter (isOpen_compl_singleton.mem_nhds hxy)).1 hK

private theorem integrable_of_continuousOn_ball {Λ : Measure (Space d)} [IsFiniteMeasure Λ]
    (hΛ : Λ (closedBall 0 1)ᶜ = 0) {g : Space d → ℝ} (hg : ContinuousOn g (closedBall 0 1)) :
    Integrable g Λ := by
  have h : IntegrableOn g (closedBall 0 1) Λ := hg.integrableOn_compact (isCompact_closedBall 0 1)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hΛ)] at h

private theorem continuous_cubeCutoff (a : Space d) (ℓ : ℝ) : Continuous (cubeCutoff a ℓ) := by
  have := continuous_infDist_pt (cube a ℓ)
  unfold cubeCutoff; fun_prop

private theorem cubeCutoff_nonneg (a : Space d) (ℓ : ℝ) (y : Space d) : 0 ≤ cubeCutoff a ℓ y :=
  le_max_left _ _

private theorem cubeCutoff_le_one (a : Space d) (ℓ : ℝ) (y : Space d) : cubeCutoff a ℓ y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem cubeCutoff_eq_one {a y : Space d} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : infDist y (cube a ℓ) ≤ ℓ / 8) : cubeCutoff a ℓ y = 1 := by
  have : 1 ≤ 2 - 8 * infDist y (cube a ℓ) / ℓ := by
    rw [le_sub_comm, div_le_iff₀ hℓ]; linarith
  rw [cubeCutoff, min_eq_left this, max_eq_right zero_le_one]

private theorem cubeCutoff_mem_fatCube {a y : Space d} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : cubeCutoff a ℓ y ≠ 0) : y ∈ fatCube a ℓ := by
  have h1 : infDist y (cube a ℓ) ≤ ℓ / 4 := by
    by_contra! hc
    refine h (max_eq_left (min_le_of_right_le ?_))
    rw [sub_nonpos, le_div_iff₀ hℓ]; linarith
  have hne : (cube a ℓ).Nonempty := ⟨a, fun i ↦ ⟨le_rfl, le_add_of_nonneg_right hℓ.le⟩⟩
  obtain ⟨z, hz, hyz⟩ := (isCompact_cube a ℓ).exists_infDist_eq_dist hne y
  exact mem_cthickening_of_dist_le y z _ _ hz (hyz ▸ h1)

/-- **Claim 2.** Far from the origin, the part of the limit measure of `v (R ·)` outside the cut-off
of a cube contributes at most `1 / 2` on the cube. -/
private theorem exists_integral_cutoff_le (hd : 3 ≤ d) {v : Space d → ℝ}
    (hv : SuperharmonicOn v univ) (hv1 : ∀ x, v x ≤ 1) (hinf : ∀ ε > (0 : ℝ), ∃ x, v x < ε) :
    ∃ j₀ : ℕ, ∀ (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}) (R : ℝ) (Λ : Measure (Space d)),
      j₀ ≤ q.1 → 8 * √d * 3 ^ q.1 ≤ R → IsLimitMeasure (fun x ↦ v (R • x)) Λ →
      ∀ x : Space d, R • x ∈ cube (spaceCorner q) (3 ^ q.1) →
        ∫ y, (1 - cubeCutoff (spaceCorner q) (3 ^ q.1) (R • y)) * quotientKernel d x y ∂Λ ≤
          1 / 2 := by
  have : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have hd0 : d ≠ 0 := by omega
  set H : ℝ := 3 / 2 * √d + 2 with hH
  obtain ⟨C, hC, hK⟩ := exists_quotientKernel_le_mul hd (H := H) (by positivity)
  obtain ⟨R₀, hR₀⟩ := hv.exists_shell_lt hd0 hinf (ε := (4 * C)⁻¹) (by positivity)
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt R₀ (show (1 : ℝ) < 3 by norm_num)
  refine ⟨j₀, fun q R Λ hj hR hΛ x hx ↦ ?_⟩
  have := hΛ.isFiniteMeasure
  set s : ℝ := 3 ^ q.1 with hs
  have hs0 : 0 < s := by positivity
  have hsR : 8 * s ≤ R := le_trans (by nlinarith) hR
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hsR
  obtain ⟨x', -, hx'2, hvx'⟩ := hR₀ s
    (hj₀.le.trans (pow_le_pow_right₀ (by norm_num) hj))
  set z : Space d := R⁻¹ • x'
  have hRz : R • z = x' := smul_inv_smul₀ hR0.ne' x'
  have hnorm : ∀ w : Space d, ‖w‖ = ‖R • w‖ / R := fun w ↦ by
    rw [norm_smul, Real.norm_of_nonneg hR0.le, mul_div_cancel_left₀ _ hR0.ne']
  have hxn := (norm_bounds_of_mem_spaceCube hx).2
  rw [← hs] at hxn
  have hxh : ‖x‖ ≤ 1 / 2 := by
    rw [hnorm, div_le_iff₀ hR0]
    nlinarith
  have hzh : ‖z‖ ≤ 1 / 2 := by
    rw [hnorm, hRz, div_le_iff₀ hR0]
    linarith
  have hx1 : ‖x‖ < 1 := by linarith
  have hz1 : ‖z‖ < 1 := by linarith
  have hℓ : 0 < s / R := by positivity
  have hxz : dist x z ≤ H * (s / R) := by
    rw [dist_eq_norm, hnorm, smul_sub, hRz, ← mul_div_assoc, div_le_div_iff_of_pos_right hR0]
    refine (norm_sub_le _ _).trans ?_
    rw [hH]; linarith
  set χ : Space d → ℝ := fun y ↦ cubeCutoff (spaceCorner q) s (R • y)
  have hχc : Continuous χ := (continuous_cubeCutoff _ _).comp (continuous_const_smul R)
  have hfar : ∀ y, χ y ≠ 1 → s / R / 8 < dist x y := by
    intro y hy
    by_contra! hc
    refine hy (cubeCutoff_eq_one hs0 ?_)
    refine (infDist_le_dist_of_mem hx).trans ?_
    rw [dist_smul₀, Real.norm_of_nonneg hR0.le, dist_comm]
    calc R * dist x y ≤ R * (s / R / 8) := mul_le_mul_of_nonneg_left hc hR0.le
      _ = s / 8 := by field_simp
  set g : Space d → ℝ := fun y ↦ (1 - χ y) * quotientKernel d x y with hg
  have hnear : ∀ᶠ y in 𝓝 x, 1 - χ y = 0 := by
    filter_upwards [ball_mem_nhds x (show 0 < s / R / 8 by positivity)] with y hy
    rw [mem_ball, dist_comm] at hy
    by_contra hc
    exact (hfar y fun h ↦ hc (by rw [h, sub_self])).not_gt hy
  have hgc : ContinuousOn g (closedBall 0 1) :=
    continuousOn_cut_mul_kernel hd (continuous_const.sub hχc) hx1 hnear
  have h1χ : ∀ y, 0 ≤ 1 - χ y := fun y ↦ sub_nonneg.2 (cubeCutoff_le_one _ _ _)
  have h1χ' : ∀ y, 1 - χ y ≤ 1 := fun y ↦ sub_le_self _ (cubeCutoff_nonneg _ _ _)
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ by
    by_cases hy : x = y
    · have h0 := hnear.self_of_nhds
      simp only [hg, ← hy, h0, zero_mul, le_refl]
    exact mul_nonneg (h1χ y) (quotientKernel_nonneg hd hx1 hy)
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ closedBall (0 : Space d) 1, g y ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space d) 1).bddAbove_image hgc
    exact ⟨max B 0, le_max_right _ _, fun y hy ↦
      (hB (mem_image_of_mem _ hy)).trans (le_max_left _ _)⟩
  have hatom : Λ {z} = 0 :=
    hΛ.measure_singleton hd (fun w _ ↦ hv1 _) (mem_ball_zero_iff.2 hz1)
  obtain ⟨U, hzU, hUo, hU⟩ := Set.exists_isOpen_lt_of_lt (μ := Λ) {z}
    (ENNReal.ofReal (4 * (B + 1))⁻¹) (by rw [hatom]; exact ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.1 hUo z (hzU rfl)
  set ψ := bump z η with hψ
  have hψc : ContinuousOn (fun y ↦ ψ y * quotientKernel d z y) (closedBall 0 1) :=
    continuousOn_cut_mul_kernel hd (continuous_bump _ _) hz1 (bump_eventually_eq_zero z hη)
  have hψi : Integrable (fun y ↦ ψ y * quotientKernel d z y) Λ :=
    integrable_of_continuousOn_ball hΛ.compl_closedBall hψc
  have hUi : Integrable (fun y ↦ U.indicator (fun _ ↦ B) y) Λ :=
    (integrable_const B).indicator hUo.measurableSet
  have hle : ∀ᵐ y ∂Λ, g y ≤ C * (ψ y * quotientKernel d z y) + U.indicator (fun _ ↦ B) y := by
    filter_upwards [mem_ae_iff.2 hΛ.compl_closedBall] with y hy
    have hy1 := mem_closedBall_zero_iff.1 hy
    have h1 : ψ y * g y ≤ C * (ψ y * quotientKernel d z y) := by
      by_cases hψ0 : ψ y = 0
      · simp [hψ0]
      have hyz : y ≠ z := fun h ↦
        hψ0 (h ▸ (bump_eventually_eq_zero z hη).self_of_nhds)
      rw [mul_left_comm C]
      refine mul_le_mul_of_nonneg_left ?_ (bump_nonneg _ _ _)
      by_cases hχ1 : χ y = 1
      · simp only [hg, hχ1, sub_self, zero_mul]
        exact mul_nonneg hC.le (quotientKernel_nonneg hd hz1 hyz.symm)
      have h2 := hfar y hχ1
      have h3 := hK x z y (s / R) hxh hzh hℓ hxz h2.le hy1 hyz
      refine le_trans ?_ h3
      exact mul_le_of_le_one_left (quotientKernel_nonneg hd hx1
        (dist_pos.1 (lt_trans (by positivity) h2))) (h1χ' y)
    have h2 : (1 - ψ y) * g y ≤ U.indicator (fun _ ↦ B) y := by
      by_cases hyU : y ∈ U
      · rw [indicator_of_mem hyU]
        refine le_trans (mul_le_of_le_one_left (hg0 y) ?_) (hB y hy)
        exact sub_le_self _ (bump_nonneg _ _ _)
      · have : η ≤ dist y z := not_lt.1 fun h ↦ hyU (hηU h)
        rw [indicator_of_notMem hyU, hψ, bump_eq_one hη this, sub_self, zero_mul]
    linear_combination h1 + h2
  have hΛU : Λ.real U ≤ (4 * (B + 1))⁻¹ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hU.le
  have h0 : ∫ y, ψ y * quotientKernel d z y ∂Λ ≤ v (R • z) :=
    hΛ.integral_le z (mem_ball_zero_iff.2 hz1) ψ (continuous_bump _ _) (bump_nonneg _ _)
      (bump_le_one _ _) (bump_eventually_eq_zero z hη)
  calc ∫ y, g y ∂Λ
      ≤ ∫ y, (C * (ψ y * quotientKernel d z y) + U.indicator (fun _ ↦ B) y) ∂Λ :=
        integral_mono_ae (integrable_of_continuousOn_ball hΛ.compl_closedBall hgc)
          ((hψi.const_mul C).add hUi) hle
    _ = C * ∫ y, ψ y * quotientKernel d z y ∂Λ + Λ.real U * B := by
        rw [integral_add (hψi.const_mul C) hUi, integral_const_mul,
          integral_indicator_const _ hUo.measurableSet, smul_eq_mul]
    _ ≤ C * (4 * C)⁻¹ + (4 * (B + 1))⁻¹ * B := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC.le)
          (mul_le_mul_of_nonneg_right hΛU hB0)
        rw [hRz] at h0
        exact h0.trans hvx'.le
    _ ≤ 1 / 4 + 1 / 4 := by
        refine add_le_add (le_of_eq (by field_simp)) ?_
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
    _ = 1 / 2 := by norm_num

/-- The terms of the series (21) that are far from the origin are bounded by integrals against the
limit measure of `v (R ·)` of the kernel with pole at the origin. -/
private theorem exists_term_le_integral (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}) (R η : ℝ) (A : Set (Space d))
      (v : Space d → ℝ) (Λ : Measure (Space d)), (∀ x ∈ A, v x = 1) →
      8 * √d * 3 ^ q.1 ≤ R → 0 < η → 4 * R * η ≤ 1 → IsLimitMeasure (fun x ↦ v (R • x)) Λ →
      (∀ x : Space d, R • x ∈ cube (spaceCorner q) (3 ^ q.1) →
        ∫ y, (1 - cubeCutoff (spaceCorner q) (3 ^ q.1) (R • y)) * quotientKernel d x y ∂Λ ≤
          1 / 2) →
      ENNReal.ofReal ((((3 : ℝ) ^ q.1) ^ (d - 2))⁻¹) *
          capacity (A ∩ cube (spaceCorner q) (3 ^ q.1)) ≤
        ENNReal.ofReal (C * ∫ y, cubeCutoff (spaceCorner q) (3 ^ q.1) (R • y) *
          (bump 0 η y * quotientKernel d 0 y) ∂Λ) := by
  have : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  obtain ⟨c, hc, hnewt⟩ := exists_mul_newtonianKernel_le hd (κ := 1) one_pos
  have hcd := newtonConst_pos hd
  set m : ℕ := d - 2
  refine ⟨8 * newtonConst d * (2 * √d) ^ m / c, by positivity,
    fun q R η A v Λ hvA hR hη hRη hΛ hcl ↦ ?_⟩
  have := hΛ.isFiniteMeasure
  set s : ℝ := 3 ^ q.1
  have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hs0 : 0 < s := by positivity
  have hsR : 8 * s ≤ R := le_trans (by nlinarith) hR
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hsR
  have hnorm : ∀ w : Space d, ‖w‖ = ‖R • w‖ / R := fun w ↦ by
    rw [norm_smul, Real.norm_of_nonneg hR0.le, mul_div_cancel_left₀ _ hR0.ne']
  set χ : Space d → ℝ := fun y ↦ cubeCutoff (spaceCorner q) s (R • y)
  have hχc : Continuous χ := (continuous_cubeCutoff _ _).comp (continuous_const_smul R)
  have hsupp : ∀ y, χ y ≠ 0 → s / (4 * R) ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * √d * s / R := by
    intro y hy
    have h := norm_bounds_of_mem_fatCube (cubeCutoff_mem_fatCube hs0 hy)
    rw [hnorm y]
    constructor
    · rw [show s / (4 * R) = s / 4 / R by ring]
      exact div_le_div_of_nonneg_right h.1 hR0.le
    · exact div_le_div_of_nonneg_right h.2 hR0.le
  have hsmall : ∀ y : Space d, ‖y‖ ≤ 2 * √d * s / R → ‖y‖ ≤ 1 / 4 := by
    intro y hy
    refine hy.trans ?_
    rw [div_le_iff₀ hR0]; nlinarith
  set Q : Set (Space d) := R⁻¹ • cube (spaceCorner q) s
  set E : Set (Space d) := R⁻¹ • (A ∩ cube (spaceCorner q) s) with hE
  have hmemQ : ∀ x, x ∈ Q ↔ R • x ∈ cube (spaceCorner q) s := fun x ↦
    mem_inv_smul_set_iff₀ hR0.ne' _ _
  have hQc : IsCompact Q := (isCompact_cube _ _).smul R⁻¹
  have hQball : Q ⊆ ball 0 1 := by
    intro x hx
    have h := (norm_bounds_of_mem_spaceCube ((hmemQ x).1 hx)).2
    rw [mem_ball_zero_iff, hnorm, div_lt_one hR0]
    change ‖R • x‖ ≤ 3 / 2 * √d * s at h
    nlinarith
  have hts : tsupport χ ⊆ ball 0 1 := by
    have : tsupport χ ⊆ closedBall 0 (1 / 4) := by
      refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
      exact mem_closedBall_zero_iff.2 (hsmall y (hsupp y hy).2)
    exact this.trans (closedBall_subset_ball (by norm_num))
  have hone : ∀ᶠ y in 𝓝ˢ Q, χ y = 1 := by
    have hopen : IsOpen {y : Space d | infDist (R • y) (cube (spaceCorner q) s) < s / 8} :=
      isOpen_lt ((continuous_infDist_pt _).comp (continuous_const_smul R)) continuous_const
    refine eventually_of_mem (hopen.mem_nhdsSet.2 fun x hx ↦ ?_)
      fun y hy ↦ cubeCutoff_eq_one hs0 (le_of_lt hy)
    rw [mem_ofPred_eq, infDist_zero_of_mem ((hmemQ x).1 hx)]
    positivity
  have hcap := hΛ.capacity_le Q E χ (1 / 2) hQc (smul_set_mono inter_subset_right) hQball hχc
    (fun _ ↦ cubeCutoff_nonneg _ _ _) (fun _ ↦ cubeCutoff_le_one _ _ _) hts hone (by norm_num)
    (fun x hx ↦ (hvA _ ((mem_inv_smul_set_iff₀ hR0.ne' _ _).1 hx).1).ge)
    (fun x hx ↦ (hcl x ((hmemQ x).1 hx)).trans (by norm_num))
  have hscale : capacity (A ∩ cube (spaceCorner q) s) = ENNReal.ofReal (R ^ m) * capacity E := by
    rw [← capacity_smul hR0, hE, smul_inv_smul₀ hR0.ne']
  -- the integrals against `Λ`
  set ψ := bump (0 : Space d) η
  have h0 : ‖(0 : Space d)‖ < 1 := by simp
  have hψK : ContinuousOn (fun y ↦ ψ y * quotientKernel d 0 y) (closedBall 0 1) :=
    continuousOn_cut_mul_kernel hd (continuous_bump _ _) h0 (bump_eventually_eq_zero 0 hη)
  have hF : Integrable (fun y ↦ χ y * (ψ y * quotientKernel d 0 y)) Λ :=
    integrable_of_continuousOn_ball hΛ.compl_closedBall (hχc.continuousOn.mul hψK)
  have hG : Integrable (fun y ↦ χ y / (1 - ‖y‖)) Λ := by
    refine (integrable_const (2 : ℝ)).mono'
      (hχc.measurable.div (measurable_const.sub measurable_norm)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    by_cases hy : χ y = 0
    · simp [hy]
    have h1 := hsmall y (hsupp y hy).2
    have h2 : 0 ≤ χ y := cubeCutoff_nonneg _ _ _
    have h3 : χ y ≤ 1 := cubeCutoff_le_one _ _ _
    rw [Real.norm_of_nonneg (div_nonneg h2 (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  have hpt : ∀ y, (R / s) ^ m * (χ y / (1 - ‖y‖)) ≤
      2 * (2 * √d) ^ m / c * (χ y * (ψ y * quotientKernel d 0 y)) := by
    intro y
    by_cases hy : χ y = 0
    · simp [hy]
    obtain ⟨hlow, hup⟩ := hsupp y hy
    have h1 := hsmall y hup
    have h2 : 0 ≤ χ y := cubeCutoff_nonneg _ _ _
    have hy0 : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hlow
    have hy1 : ‖y‖ < 1 := by linarith
    have hψ1 : ψ y = 1 := by
      refine bump_eq_one hη ?_
      rw [dist_zero_right]
      refine le_trans ?_ hlow
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hne : (0 : Space d) ≠ y := fun h ↦ by simp [← h] at hy0
    have hK : c * (‖y‖ ^ m)⁻¹ ≤ quotientKernel d 0 y := by
      have h := hnewt 0 y h0 hy1 hne (by simp; linarith) (by simp; linarith)
      rw [zero_sub, norm_neg] at h
      refine h.trans ?_
      rw [quotientKernel, ite_eq_left hy1]
      exact le_div_self (ballGreenKernel_pos (by omega) h0 hy1 hne.symm).le (by linarith)
        (by linarith)
    have hpow : (R / s) ^ m ≤ (2 * √d) ^ m * (‖y‖ ^ m)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hy0 _), ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [le_div_iff₀ hR0] at hup
      rw [div_mul_eq_mul_div, div_le_iff₀ hs0]
      linarith
    have h4 : χ y / (1 - ‖y‖) ≤ 2 * χ y := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc (R / s) ^ m * (χ y / (1 - ‖y‖))
        ≤ ((2 * √d) ^ m * (‖y‖ ^ m)⁻¹) * (2 * χ y) :=
          mul_le_mul hpow h4 (div_nonneg h2 (by linarith)) (by positivity)
      _ = 2 * (2 * √d) ^ m / c * (χ y * (c * (‖y‖ ^ m)⁻¹)) := by field_simp
      _ ≤ 2 * (2 * √d) ^ m / c * (χ y * (ψ y * quotientKernel d 0 y)) := by
          rw [hψ1, one_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK h2) (by positivity)
  have hint : (R / s) ^ m * ∫ y, χ y / (1 - ‖y‖) ∂Λ ≤
      2 * (2 * √d) ^ m / c * ∫ y, χ y * (ψ y * quotientKernel d 0 y) ∂Λ := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono (hG.const_mul _) (hF.const_mul _) hpt
  rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show (s ^ m)⁻¹ * R ^ m = (R / s) ^ m by rw [div_pow, inv_mul_eq_div]]
  refine (mul_le_mul_right hcap _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (R / s) ^ m * (2 * newtonConst d / (1 / 2) * ∫ y, χ y / (1 - ‖y‖) ∂Λ)
      = 4 * newtonConst d * ((R / s) ^ m * ∫ y, χ y / (1 - ‖y‖) ∂Λ) := by ring
    _ ≤ 4 * newtonConst d *
          (2 * (2 * √d) ^ m / c * ∫ y, χ y * (ψ y * quotientKernel d 0 y) ∂Λ) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by ring

/-- At each point a bounded number of the cut-offs of the cubes do not vanish. -/
private theorem exists_sum_cubeCutoff_le (hd : d ≠ 0) :
    ∃ n : ℕ, ∀ (y : Space d) (F : Finset (ℕ × {m : Fin d → Fin 3 // m ≠ 1})),
      ∑ q ∈ F, cubeCutoff (spaceCorner q) (3 ^ q.1) y ≤ n := by
  classical
  obtain ⟨n, hn⟩ := exists_encard_side_le d (2 * √d)⁻¹ 4 (by positivity)
  refine ⟨n, fun y F ↦ ?_⟩
  set G := F.filter fun q ↦ cubeCutoff (spaceCorner q) (3 ^ q.1) y ≠ 0
  have hsum : ∑ q ∈ F, cubeCutoff (spaceCorner q) (3 ^ q.1) y =
      ∑ q ∈ G, cubeCutoff (spaceCorner q) (3 ^ q.1) y := (Finset.sum_filter_ne_zero F).symm
  have hcard : G.card ≤ n := by
    rcases G.eq_empty_or_nonempty with he | ⟨q₀, hq₀⟩
    · simp [he]
    have h : ∀ q ∈ G, (3 : ℝ) ^ q.1 / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * √d * 3 ^ q.1 := fun q hq ↦
      norm_bounds_of_mem_fatCube
        (cubeCutoff_mem_fatCube (by positivity) (Finset.mem_filter.1 hq).2)
    have hy : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) (h q₀ hq₀).1
    have hsub : (G : Set (ℕ × {m : Fin d → Fin 3 // m ≠ 1})) ⊆
        {q | (2 * √d)⁻¹ * ‖y‖ ≤ 3 ^ q.1 ∧ (3 : ℝ) ^ q.1 ≤ 4 * ‖y‖} := by
      intro q hq
      refine ⟨?_, by linarith [(h q hq).1]⟩
      rw [inv_mul_le_iff₀ (by positivity)]
      exact (h q hq).2
    have := (encard_le_encard hsub).trans (hn ‖y‖ hy)
    rw [encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  rw [hsum]
  refine (Finset.sum_le_card_nsmul G _ 1 fun q _ ↦ cubeCutoff_le_one _ _ _).trans ?_
  simpa using hcard

/-- The second half of the criterion, for a superharmonic function that is `1` on the set. -/
private theorem wienerSeries_ne_top_of_superharmonicOn (hd : 3 ≤ d) {A : Set (Space d)}
    (hA : IsClosed A) {v : Space d → ℝ} (hv : SuperharmonicOn v univ) (hv0 : ∀ x, 0 ≤ v x)
    (hv1 : ∀ x, v x ≤ 1) (hvA : ∀ x ∈ A, v x = 1) (hinf : ∀ ε > (0 : ℝ), ∃ x, v x < ε) :
    wienerSeriesAtInfinity A ≠ ∞ := by
  classical
  have hd0 : d ≠ 0 := by omega
  obtain ⟨j₀, hj₀⟩ := exists_integral_cutoff_le hd hv hv1 hinf
  obtain ⟨C, hC, hterm⟩ := exists_term_le_integral hd
  obtain ⟨n, hn⟩ := exists_sum_cubeCutoff_le (d := d) hd0
  set T : ℕ × {m : Fin d → Fin 3 // m ≠ 1} → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal ((((3 : ℝ) ^ q.1) ^ (d - 2))⁻¹) *
      capacity (A ∩ cube (spaceCorner q) (3 ^ q.1))
  have hTfin : ∀ q, T q ≠ ∞ := fun q ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (capacity_lt_top hd ((isCompact_cube _ _).inter_left hA).isBounded).ne
  have hlow : {q : ℕ × {m : Fin d → Fin 3 // m ≠ 1} | q.1 < j₀}.Finite :=
    (finite_Iio j₀).prod finite_univ |>.subset fun q hq ↦ ⟨hq, mem_univ _⟩
  have hfar : ∀ F : Finset (ℕ × {m : Fin d → Fin 3 // m ≠ 1}), (∀ q ∈ F, j₀ ≤ q.1) →
      ∑ q ∈ F, T q ≤ ENNReal.ofReal (C * n) := by
    intro F hF
    set J := F.sup Prod.fst
    set R : ℝ := 8 * √d * 3 ^ J
    have hR0 : 0 < R := by positivity
    have hvR : SuperharmonicOn (fun x ↦ v (R • x)) univ := hv.comp_smul hR0
    obtain ⟨f, hf, hf0, hfs, hflim⟩ := SuperharmonicOn.exists_tendsto_greenPotential hd
      (hvR.mono (subset_univ _)) (fun x _ ↦ hv0 _) (fun x _ ↦ hv1 _)
    obtain ⟨Λ, hΛ⟩ := exists_isLimitMeasure hd (fun n ↦ (hf n).continuous) hf0 hfs hflim
    have := hΛ.isFiniteMeasure
    set η : ℝ := (4 * R)⁻¹ with hη
    have hη0 : 0 < η := by positivity
    have h0 : ‖(0 : Space d)‖ < 1 := by simp
    have hψK : ContinuousOn (fun y ↦ bump 0 η y * quotientKernel d 0 y) (closedBall 0 1) :=
      continuousOn_cut_mul_kernel hd (continuous_bump _ _) h0 (bump_eventually_eq_zero 0 hη0)
    set F' : ℕ × {m : Fin d → Fin 3 // m ≠ 1} → Space d → ℝ := fun q y ↦
      cubeCutoff (spaceCorner q) (3 ^ q.1) (R • y) * (bump 0 η y * quotientKernel d 0 y)
    have hFi : ∀ q, Integrable (F' q) Λ := fun q ↦
      integrable_of_continuousOn_ball hΛ.compl_closedBall
        (((continuous_cubeCutoff _ _).comp (continuous_const_smul R)).continuousOn.mul hψK)
    have hJq : ∀ q ∈ F, 8 * √d * 3 ^ q.1 ≤ R := fun q hq ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Finset.le_sup hq))
        (by positivity)
    have h1 : ∀ q ∈ F, T q ≤ ENNReal.ofReal (C * ∫ y, F' q y ∂Λ) := fun q hq ↦
      hterm q R η A v Λ hvA (hJq q hq) hη0 (by rw [hη]; field_simp; exact le_rfl) hΛ
        (hj₀ q R Λ (hF q hq) (hJq q hq) hΛ)
    have hF0 : ∀ q, 0 ≤ ∫ y, F' q y ∂Λ := fun q ↦ by
      refine integral_nonneg fun y ↦ mul_nonneg (cubeCutoff_nonneg _ _ _) ?_
      by_cases hy : (0 : Space d) = y
      · simp only [← hy, (bump_eventually_eq_zero 0 hη0).self_of_nhds, zero_mul, le_refl]
      exact mul_nonneg (bump_nonneg _ _ _) (quotientKernel_nonneg hd h0 hy)
    have h2 : ∑ q ∈ F, ∫ y, F' q y ∂Λ ≤ n := by
      have h3 : ∫ y, bump 0 η y * quotientKernel d 0 y ∂Λ ≤ 1 := by
        refine (hΛ.integral_le 0 (mem_ball_self one_pos) _ (continuous_bump _ _)
          (bump_nonneg _ _) (bump_le_one _ _) (bump_eventually_eq_zero 0 hη0)).trans ?_
        exact hv1 _
      have hi : Integrable (fun y ↦ bump 0 η y * quotientKernel d 0 y) Λ :=
        integrable_of_continuousOn_ball hΛ.compl_closedBall hψK
      rw [← integral_finsetSum _ fun q _ ↦ hFi q]
      calc ∫ y, ∑ q ∈ F, F' q y ∂Λ
          ≤ ∫ y, (n : ℝ) * (bump 0 η y * quotientKernel d 0 y) ∂Λ := by
            refine integral_mono (integrable_finsetSum _ fun q _ ↦ hFi q) (hi.const_mul _)
              fun y ↦ ?_
            simp only [F', ← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right (hn _ F) ?_
            by_cases hy : (0 : Space d) = y
            · simp only [← hy, (bump_eventually_eq_zero 0 hη0).self_of_nhds, zero_mul,
                le_refl]
            exact mul_nonneg (bump_nonneg _ _ _) (quotientKernel_nonneg hd h0 hy)
        _ = n * ∫ y, bump 0 η y * quotientKernel d 0 y ∂Λ := integral_const_mul _ _
        _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) h3
    calc ∑ q ∈ F, T q ≤ ∑ q ∈ F, ENNReal.ofReal (C * ∫ y, F' q y ∂Λ) := Finset.sum_le_sum h1
      _ = ENNReal.ofReal (∑ q ∈ F, C * ∫ y, F' q y ∂Λ) :=
          (ENNReal.ofReal_sum_of_nonneg fun q _ ↦ mul_nonneg hC (hF0 q)).symm
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 hC)
  have hbound : wienerSeriesAtInfinity A ≤
      ∑ q ∈ hlow.toFinset, T q + ENNReal.ofReal (C * n) := by
    refine CompleteLattice.summable.tsum_le_of_sum_le fun F ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not F fun q ↦ q.1 < j₀]
    refine add_le_add (Finset.sum_le_sum_of_subset fun q hq ↦ ?_) (hfar _ fun q hq ↦ ?_)
    · exact hlow.mem_toFinset.2 (Finset.mem_filter.1 hq).2
    · exact not_lt.1 (Finset.mem_filter.1 hq).2
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun q _ ↦ hTfin q, ENNReal.ofReal_ne_top⟩) hbound

/-- The second half of the criterion. -/
theorem AvoidableInSpace.wienerSeries_ne_top (hd : 3 ≤ d) (hA : IsClosed A)
    (h : AvoidableInSpace A) : wienerSeriesAtInfinity A ≠ ∞ := by
  obtain ⟨v, hv, hv0, hv1, hvA, hinf⟩ := h.exists_superharmonicOn hA
  exact wienerSeries_ne_top_of_superharmonicOn hd hA hv hv0 hv1 hvA hinf

/-- **The Wiener criterion at infinity**: a closed subset `A` of `ℝᵈ` is avoidable if and only if
the series (21) is finite. -/
theorem avoidableInSpace_iff (hd : 3 ≤ d) (hA : IsClosed A) :
    AvoidableInSpace A ↔ wienerSeriesAtInfinity A ≠ ∞ :=
  ⟨AvoidableInSpace.wienerSeries_ne_top hd hA, avoidableInSpace_of_wienerSeries hd hA⟩

end PD
