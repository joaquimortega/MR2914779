/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Bridge
public import PercolationDiffusion.Green
public import PercolationDiffusion.Whitney
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution

/-!
# Lemma 1, first half: a finite Wiener-type series implies avoidability

If `W(A, τ) < ∞` for the points `τ` of a set of positive measure on the sphere, then `A` is
avoidable (`avoidable_of_wienerSeries_lt_top`). The superharmonic function that shows it is
`1 - h + ∑ₖ Hₖ pₖ`: here `h` is the harmonic measure of a set `T` on which the series is bounded,
`Hₖ` its supremum on the cube `Qₖ` and `pₖ` a Green potential with `pₖ ≥ 1` on `A ∩ Qₖ`.
This is the sufficiency half of Lemma 1 of the paper. Blueprint: `blueprint/M05_LemmaOne.md`,
Part 1.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology ContDiff

namespace PD

variable {d : ℕ} {A E : Set (Space d)} {a : ℕ → Space d} {ℓ : ℕ → ℝ} {r : ℝ}

/-- The fat Whitney cubes lie in the ball, at a distance to the sphere comparable with their
sides. -/
theorem IsWhitney.half_le_one_sub_norm (h : IsWhitney a ℓ) (hd : d ≠ 0) {k : ℕ} {y : Space d}
    (hy : y ∈ fatCube (a k) (ℓ k)) :
    ℓ k / 2 ≤ 1 - ‖y‖ ∧ 1 - ‖y‖ ≤ 7 * (√d * ℓ k) := by
  have hl := h.pos k
  have h1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd)
  obtain ⟨z, hz, hyz⟩ := exists_mem_cube_dist_le_of_mem_fatCube hl.le hy
  rw [dist_eq_norm] at hyz
  have h2 := h.diam_le k z hz
  have h3 := h.one_sub_norm_le hz
  have h4 := abs_le.1 (abs_norm_sub_norm_le y z)
  constructor <;> nlinarith

/-- The fat Whitney cubes lie in the ball. -/
theorem IsWhitney.fatCube_subset_ball (h : IsWhitney a ℓ) (hd : d ≠ 0) (k : ℕ) :
    fatCube (a k) (ℓ k) ⊆ ball 0 1 := fun _ hy ↦
  mem_ball_zero_iff.2 (by linarith [(h.half_le_one_sub_norm hd hy).1, h.pos k])

/-- All but finitely many fat Whitney cubes lie outside a given ball of radius less than `1`. -/
private lemma eventually_fatCube_lt_norm (h : IsWhitney a ℓ) (hd : d ≠ 0) {ρ : ℝ} (hρ : ρ < 1) :
    ∀ᶠ k in cofinite, ∀ y ∈ fatCube (a k) (ℓ k), ρ < ‖y‖ := by
  have : (0 : ℝ) < √d := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd)
  refine (h.finite_le_side (η := (1 - ρ) / (7 * √d))
    (div_pos (by linarith) (by positivity))).subset fun k hk ↦ ?_
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hk
  obtain ⟨y, hy, hy2⟩ := hk
  have h2 := (h.half_le_one_sub_norm hd hy).2
  change (1 - ρ) / (7 * √d) ≤ ℓ k
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The distance from a point of the sphere to a set is a measurable function of the point. -/
theorem measurable_infDist_sphere (s : Set (Space d)) :
    Measurable fun τ : sphere (0 : Space d) 1 ↦ infDist (τ : Space d) s :=
  ((continuous_infDist_pt s).comp continuous_subtypeVal).measurable

/-- The kernel of the potential, off the diagonal, in terms of the norm. -/
private lemma inv_edist_pow_eq_ofReal {x y : Space d} (h : x ≠ y) (n : ℕ) :
    (edist x y ^ n)⁻¹ = ENNReal.ofReal ((‖x - y‖ ^ n)⁻¹) := by
  have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hn.le, edist_dist,
    dist_eq_norm]

/-- The potential of a measure with the density `y ↦ ∫ β (y - z) ∂μ` is the average, with the
weight `β`, of the translates of the potential of `μ`. -/
private lemma potential_withDensity_lintegral_sub (μ : Measure (Space d)) [SFinite μ]
    {β : Space d → ℝ≥0∞} (hβ : Measurable β) (x : Space d) :
    potential (volume.withDensity fun y ↦ ∫⁻ z, β (y - z) ∂μ) x =
      ∫⁻ w, potential μ (x - w) * β w := by
  set k : Space d → Space d → ℝ≥0∞ := fun u v ↦ (edist u v ^ (d - 2))⁻¹ with hk
  have hkm : Measurable fun p : Space d × Space d ↦ k p.1 p.2 := measurable_kernel
  have hshift : ∀ z w : Space d, k x (w + z) = k (x - w) z := fun z w ↦ by
    simp only [hk, edist_dist, dist_eq_norm]
    rw [show x - (w + z) = x - w - z by abel]
  have hkx : Measurable (k x) := Measurable.of_uncurry_left hkm
  have hm2 : Measurable fun p : Space d × Space d ↦ β (p.1 - p.2) :=
    hβ.comp (measurable_fst.sub measurable_snd)
  have hm3 : Measurable fun p : Space d × Space d ↦ k x p.1 * β (p.1 - p.2) :=
    (hkx.comp measurable_fst).mul hm2
  have hm4 : Measurable fun p : Space d × Space d ↦ k (x - p.2) p.1 * β p.2 :=
    (hkm.comp ((measurable_const.sub measurable_snd).prodMk measurable_fst)).mul
      (hβ.comp measurable_snd)
  have hpot : ∀ (ν : Measure (Space d)) (u : Space d), potential ν u = ∫⁻ v, k u v ∂ν :=
    fun _ _ ↦ rfl
  clear_value k
  calc potential (volume.withDensity fun y ↦ ∫⁻ z, β (y - z) ∂μ) x
      = ∫⁻ y, ∫⁻ z, k x y * β (y - z) ∂μ := by
        rw [hpot, lintegral_withDensity_eq_lintegral_mul _ hm2.lintegral_prod_right' hkx]
        refine lintegral_congr fun y ↦ ?_
        rw [Pi.mul_apply, mul_comm, lintegral_const_mul]
        exact hm2.comp measurable_prodMk_left
    _ = ∫⁻ z, (∫⁻ y, k x y * β (y - z)) ∂μ := lintegral_lintegral_swap hm3.aemeasurable
    _ = ∫⁻ z, (∫⁻ w, k (x - w) z * β w) ∂μ := by
        refine lintegral_congr fun z ↦ ?_
        rw [← lintegral_add_right_eq_self _ z]
        simp only [add_sub_cancel_right, hshift]
    _ = ∫⁻ w, ∫⁻ z, k (x - w) z * β w ∂μ := lintegral_lintegral_swap hm4.aemeasurable
    _ = _ := by
        refine lintegral_congr fun w ↦ ?_
        rw [hpot, lintegral_mul_const]
        exact Measurable.of_uncurry_left hkm

/-- A potential with a smooth compactly supported bump as kernel: the mollification of a finite
measure `μ` by a smooth density supported in `ball 0 η` has mass `μ(ℝᵈ)`, is smooth, and its
potential is at least `1` where the potential of `μ` is at least `1` in the `η`-neighbourhood. -/
private lemma exists_mollified_density (μ : Measure (Space d)) [IsFiniteMeasure μ] {η : ℝ}
    (hη : 0 < η) :
    ∃ g : Space d → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ y, (∀ᵐ z ∂μ, η ≤ dist y z) → g y = 0) ∧
      ∫⁻ y, ENNReal.ofReal (g y) = μ univ ∧
      ∀ x, (∀ w, ‖w‖ < η → 1 ≤ potential μ (x - w)) →
        1 ≤ potential (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x := by
  let φ : ContDiffBump (0 : Space d) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  set β : Space d → ℝ := φ.normed volume with hβ
  have hβ0 : ∀ w, 0 ≤ β w := fun w ↦ φ.nonneg_normed w
  have hβc : ContDiff ℝ ∞ β := φ.contDiff_normed
  have hβs : HasCompactSupport β := φ.hasCompactSupport_normed
  have hβm : Measurable β := hβc.continuous.measurable
  have hβ1 : ∫⁻ w, ENNReal.ofReal (β w) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed (ae_of_all _ hβ0),
      φ.integral_normed, ENNReal.ofReal_one]
  have hβz : ∀ w, β w ≠ 0 → ‖w‖ < η := fun w hw ↦ by
    have : w ∈ Function.support β := hw
    rw [hβ, φ.support_normed_eq] at this
    exact mem_ball_zero_iff.1 this
  set g : Space d → ℝ := fun y ↦ ∫ z, β (y - z) ∂μ with hg
  have hgint : ∀ y, Integrable (fun z ↦ β (y - z)) μ := fun y ↦ by
    obtain ⟨M, hM⟩ := hβs.exists_bound_of_continuous hβc.continuous
    exact .of_bound (hβm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable M
      (ae_of_all _ fun z ↦ hM _)
  have hgl : ∀ y, ENNReal.ofReal (g y) = ∫⁻ z, ENNReal.ofReal (β (y - z)) ∂μ := fun y ↦
    ofReal_integral_eq_lintegral_ofReal (hgint y) (ae_of_all _ fun z ↦ hβ0 _)
  have hm2 : Measurable fun p : Space d × Space d ↦ ENNReal.ofReal (β (p.1 - p.2)) :=
    (hβm.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  refine ⟨g, ?_, fun y ↦ integral_nonneg fun z ↦ hβ0 _, ?_, ?_, ?_⟩
  · have e : g = convolution (fun _ : Space d ↦ (1 : ℝ)) β (ContinuousLinearMap.lsmul ℝ ℝ) μ := by
      funext y
      simp [hg, convolution_def]
    rw [e]
    exact hβs.contDiff_convolution_right _ (locallyIntegrable_const 1) hβc
  · intro y hy
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hy] with z hz
    by_contra h0
    have := hβz _ h0
    rw [← dist_eq_norm] at this
    exact absurd this (not_lt.2 hz)
  · simp only [hgl]
    rw [lintegral_lintegral_swap hm2.aemeasurable]
    have : ∀ z : Space d, ∫⁻ y, ENNReal.ofReal (β (y - z)) = 1 := fun z ↦ by
      rw [lintegral_sub_right_eq_self fun w ↦ ENNReal.ofReal (β w), hβ1]
    simp only [this, lintegral_one]
  · intro x hx
    have hgd : (fun y ↦ ENNReal.ofReal (g y)) =
        fun y ↦ ∫⁻ z, ENNReal.ofReal (β (y - z)) ∂μ := funext hgl
    rw [hgd, potential_withDensity_lintegral_sub μ hβm.ennreal_ofReal x, ← hβ1]
    refine lintegral_mono fun w ↦ ?_
    by_cases h0 : β w = 0
    · simp [h0]
    exact le_mul_of_one_le_left' (hx w (hβz w h0))

/-- Far from the pole the potential of a measure is small. -/
private lemma potential_restrict_le_of_le_edist (μ : Measure (Space d)) {s : Set (Space d)}
    (hs : MeasurableSet s) {x : Space d} {r : ℝ≥0∞} (h : ∀ y ∈ s, r ≤ edist x y) :
    potential (μ.restrict s) x ≤ (r ^ (d - 2))⁻¹ * μ s := by
  rw [potential, ← setLIntegral_const]
  exact setLIntegral_mono' hs fun y hy ↦ ENNReal.inv_le_inv.2 (pow_le_pow_left (h y hy) _)

/-- The potential of a probability measure carried by the points near to the pole is large. -/
private lemma le_potential_of_ae_edist_le (m : Measure (Space d)) [IsProbabilityMeasure m]
    {x : Space d} {R : ℝ≥0∞} (h : ∀ᵐ y ∂m, edist x y ≤ R) :
    (R ^ (d - 2))⁻¹ ≤ potential m x := by
  have : (R ^ (d - 2))⁻¹ = ∫⁻ _, (R ^ (d - 2))⁻¹ ∂m := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [this, potential]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with y hy
  exact ENNReal.inv_le_inv.2 (pow_le_pow_left hy _)

/-- **Localization.** A finite measure whose potential is greater than `1` on a subset of a cube
can be replaced by one carried by the `s / 8`-neighbourhood of the cube, with comparable mass. -/
private lemma exists_localized_measure (hd : 3 ≤ d) (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (b : Space d) {s : ℝ} (hs : 0 < s) :
    ∃ ν : Measure (Space d), IsFiniteMeasure ν ∧
      ν univ ≤ ENNReal.ofReal ((8 * √d) ^ (d - 2)) * μ univ ∧
      ν (cthickening (s / 8) (cube b s))ᶜ = 0 ∧
      ∀ x ∈ cube b s, potential μ x ≤ potential ν x := by
  have h1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  set Q := cube b s
  set Q' := cthickening (s / 8) Q with hQ'
  set C : ℝ≥0∞ := ENNReal.ofReal ((8 * √d) ^ (d - 2)) with hC
  have hC1 : 1 ≤ C := by
    rw [hC, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))
  have hQm : MeasurableSet Q := (isCompact_cube _ _).measurableSet
  have hQ'm : MeasurableSet Q' := isClosed_cthickening.measurableSet
  have hQQ' : Q ⊆ Q' := self_subset_cthickening _
  have hvol : volume Q = ENNReal.ofReal (s ^ d) := volume_cube hs.le b
  have hvol0 : volume Q ≠ 0 := by
    rw [hvol]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hvolt : volume Q ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  set m : Measure (Space d) := (volume Q)⁻¹ • volume.restrict Q with hm
  have hm1 : m univ = 1 := by
    rw [hm, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hvol0 hvolt]
  have : IsProbabilityMeasure m := ⟨hm1⟩
  have hmQ : m Q'ᶜ = 0 := by
    have : Q'ᶜ ∩ Q = ∅ := by
      rw [← disjoint_iff_inter_eq_empty]
      exact disjoint_compl_left.mono_right hQQ'
    rw [hm, smul_apply, Measure.restrict_apply hQ'm.compl, this, measure_empty,
      smul_zero]
  set ν : Measure (Space d) := μ.restrict Q' + (C * μ Q'ᶜ) • m with hν
  have hνu : ν univ = μ Q' + C * μ Q'ᶜ := by
    rw [hν, add_apply, Measure.restrict_apply_univ, smul_apply, hm1,
      smul_eq_mul, mul_one]
  have hmass : ν univ ≤ C * μ univ := by
    rw [hνu, ← measure_add_measure_compl hQ'm, mul_add]
    exact add_le_add (le_mul_of_one_le_left' hC1) le_rfl
  refine ⟨ν, ⟨hmass.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩,
    hmass, ?_, fun x hx ↦ ?_⟩
  · rw [hν, add_apply, smul_apply, hmQ, smul_zero, add_zero,
      Measure.restrict_apply hQ'm.compl, compl_inter_self, measure_empty]
  set n := d - 2
  set D : ℝ≥0∞ := ENNReal.ofReal (s / 8) ^ n with hD
  set D' : ℝ≥0∞ := ENNReal.ofReal (√d * s) ^ n with hD'
  have hDD : D' = C * D := by
    rw [hD', hC, hD, ENNReal.ofReal_pow (by positivity), ← mul_pow,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  have hfar : potential (μ.restrict Q'ᶜ) x ≤ D⁻¹ * μ Q'ᶜ := by
    refine potential_restrict_le_of_le_edist μ hQ'm.compl fun y hy ↦
      le_of_lt (not_le.1 fun hc ↦ hy ?_)
    rw [hQ', mem_cthickening_iff]
    exact (infEDist_le_edist_of_mem hx).trans (by rwa [edist_comm])
  have hnear : D'⁻¹ ≤ potential m x := by
    refine le_potential_of_ae_edist_le m ?_
    have : ∀ᵐ y ∂m, y ∈ Q := by
      rw [hm]
      exact Measure.ae_smul_measure (ae_restrict_mem hQm) _
    filter_upwards [this] with y hy
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (dist_le_of_mem_cube hx hy)
  have hCD : C * D'⁻¹ = D⁻¹ := by
    rw [hDD, ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel (one_pos.trans_le hC1).ne' ENNReal.ofReal_ne_top, one_mul]
  calc potential μ x = potential (μ.restrict Q') x + potential (μ.restrict Q'ᶜ) x := by
        rw [← potential_add, Measure.restrict_add_restrict_compl hQ'm]
    _ ≤ potential (μ.restrict Q') x + potential ((C * μ Q'ᶜ) • m) x := by
        refine add_le_add le_rfl (hfar.trans ?_)
        rw [potential_smul, ← hCD]
        calc C * D'⁻¹ * μ Q'ᶜ = C * μ Q'ᶜ * D'⁻¹ := by ring
          _ ≤ _ := by gcongr
    _ = potential ν x := (potential_add _ _ _).symm

/-- A compact subset `E` of a cube of side `ℓ` has a smooth density `g ≥ 0`, carried by the fat
cube, with mass at most `C cap E` (up to an error) and Newtonian potential at least `1` on `E`. -/
theorem exists_density_of_capacity_lt (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (b : Space d) (s : ℝ) (E : Set (Space d)) (t : ℝ≥0), 0 < s →
      E ⊆ cube b s → IsCompact E → capacity E < t →
      ∃ g : Space d → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 ≤ g y) ∧ tsupport g ⊆ fatCube b s ∧
        ∫⁻ y, ENNReal.ofReal (g y) ≤ C * t ∧
        ∀ x ∈ E, 1 ≤ potential (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x := by
  have h1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  refine ⟨((8 * √d) ^ (d - 2)).toNNReal, Real.toNNReal_pos.2 (pow_pos (by linarith) _),
    fun b s E t hs hE hEc hcap ↦ ?_⟩
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, contDiff_const, fun _ ↦ le_rfl, by simp, by simp, by simp⟩
  obtain ⟨μ, hμ⟩ := iInf_lt_iff.1 hcap
  obtain ⟨hpot, hμt⟩ := iInf_lt_iff.1 hμ
  have hμ0 : μ univ ≠ 0 := fun h0 ↦ by
    have := hpot x₀ hx₀
    rw [Measure.measure_univ_eq_zero.1 h0] at this
    simp [potential] at this
  have hμtop : μ univ ≠ ⊤ := hμt.ne_top
  obtain ⟨m, hm1, hm2⟩ := exists_between hμt
  set c : ℝ≥0∞ := m / μ univ with hc
  have hc1 : 1 < c := by
    rw [hc, ENNReal.lt_div_iff_mul_lt (Or.inl hμ0) (Or.inl hμtop), one_mul]
    exact hm1
  have hcm : c * μ univ = m := ENNReal.div_mul_cancel hμ0 hμtop
  have : IsFiniteMeasure (c • μ) := ⟨by
    rw [smul_apply, smul_eq_mul, hcm]
    exact hm2.trans ENNReal.coe_lt_top⟩
  obtain ⟨ν, hνf, hνu, hνs, hνp⟩ := exists_localized_measure hd (c • μ) b hs
  have hW : IsOpen {x | 1 < potential ν x} :=
    (lowerSemicontinuous_potential ν).isOpen_preimage 1
  have hEW : E ⊆ {x | 1 < potential ν x} := fun x hx ↦ by
    refine lt_of_lt_of_le ?_ (hνp x (hE hx))
    rw [potential_smul]
    exact hc1.trans_le (le_mul_of_one_le_right' (hpot x hx))
  obtain ⟨η₀, hη₀, hsub⟩ := hEc.exists_cthickening_subset_open hW hEW
  set η := min η₀ (s / 8)
  have hη0 : 0 < η := lt_min hη₀ (by positivity)
  obtain ⟨g, hg, hg0, hgz, hgm, hgp⟩ := exists_mollified_density ν hη0
  refine ⟨g, hg, hg0, ?_, ?_, fun x hx ↦ hgp x fun w hw ↦ ?_⟩
  · refine closure_minimal (fun y hy ↦ ?_) (isClosed_cthickening)
    by_contra hy'
    refine hy (hgz y ?_)
    have : ∀ᵐ z ∂ν, z ∈ cthickening (s / 8) (cube b s) := mem_ae_iff.2 hνs
    filter_upwards [this] with z hz
    by_contra hc'
    refine hy' ?_
    have h2 : y ∈ cthickening (s / 8) (cthickening (s / 8) (cube b s)) :=
      mem_cthickening_of_dist_le y z _ _ hz
        ((not_le.1 hc').le.trans (min_le_right _ _))
    have h3 := cthickening_cthickening_subset (by positivity : (0 : ℝ) ≤ s / 8)
      (by positivity : (0 : ℝ) ≤ s / 8) (cube b s) h2
    rwa [show s / 8 + s / 8 = s / 4 by ring] at h3
  · rw [hgm]
    refine hνu.trans ?_
    rw [smul_apply, smul_eq_mul, hcm]
    exact mul_le_mul_right hm2.le _
  · have h2 : x - w ∈ cthickening η₀ E := by
      refine mem_cthickening_of_dist_le _ x _ _ hx ?_
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hw.le.trans (min_le_left _ _)
    exact (show 1 < potential ν (x - w) from hsub h2).le

/-- The Poisson integral of the indicator of `T`, on the cube `Qₖ`: it is at most
`C ∫_T ℓₖ / ρₖ(τ)^d dτ`. -/
theorem exists_poissonIntegral_le (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ (T : Set (sphere (0 : Space d) 1)), MeasurableSet T → ∀ k, ∀ x ∈ cube (a k) (ℓ k),
        ENNReal.ofReal (ballPoissonIntegral (T.indicator 1) x) ≤
          C * ∫⁻ τ in T, ENNReal.ofReal (ℓ k / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d)
            ∂volume.toSphere := by
  have hd0 : d ≠ 0 := by omega
  set c : ℝ := (d : ℝ) * volume.real (ball (0 : Space d) 1) with hc
  have hc0 : 0 < c :=
    mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hd0)
      (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne)
  set C : ℝ := 10 * √d / c with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C.toNNReal, fun a ℓ hW T hT k x hx ↦ ?_⟩
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (hW.subset_ball k hx)
  have hl := hW.pos k
  have hint : Integrable (T.indicator (1 : sphere (0 : Space d) 1 → ℝ)) volume.toSphere :=
    (integrable_const (1 : ℝ)).indicator hT
  rw [ballPoissonIntegral_def, ofReal_integral_eq_lintegral_ofReal
    (integrable_ballPoissonKernel_mul hint) (ae_of_all _ fun y ↦
      mul_nonneg (ballPoissonKernel_pos_on_sphere x hx1 y).le
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _)),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← lintegral_indicator hT]
  refine lintegral_mono fun τ ↦ ?_
  by_cases hτ : τ ∈ T
  swap
  · simp [indicator_of_notMem hτ]
  rw [indicator_of_mem hτ, indicator_of_mem hτ, Pi.one_apply, mul_one]
  change _ ≤ ENNReal.ofReal C * _
  rw [← ENNReal.ofReal_mul hC0]
  refine ENNReal.ofReal_le_ofReal ?_
  set ρ := infDist (τ : Space d) (cube (a k) (ℓ k))
  have hρ0 : 0 < ρ := lt_of_lt_of_le
    (mul_pos (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd0)) hl) (hW.le_infDist k τ)
  have h2 : ρ ≤ ‖x - τ‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact infDist_le_dist_of_mem hx
  have h3 : 1 - ‖x‖ ^ 2 ≤ 10 * √d * ℓ k := by
    have h4 := hW.one_sub_norm_le hx
    have h5 : 1 - ‖x‖ ^ 2 = (1 - ‖x‖) * (1 + ‖x‖) := by ring
    rw [h5]
    calc (1 - ‖x‖) * (1 + ‖x‖) ≤ 5 * (√d * ℓ k) * 2 :=
          mul_le_mul h4 (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  rw [ballPoissonKernel_def, ← hc]
  calc (1 - ‖x‖ ^ 2) / (c * ‖x - τ‖ ^ d) ≤ 10 * √d * ℓ k / (c * ρ ^ d) := by
        gcongr
    _ = C * (ℓ k / ρ ^ d) := by
        rw [hC]
        ring

/-- The Wiener-type series is a measurable function of the point of the sphere. -/
theorem measurable_wienerSeries (a : ℕ → Space d) (ℓ : ℕ → ℝ) (A : Set (Space d)) :
    Measurable (wienerSeries a ℓ A) := by
  refine Measurable.tsum fun k ↦ ?_
  have := measurable_infDist_sphere (cube (a k) (ℓ k))
  exact (measurable_const.div (this.pow_const d)).ennreal_ofReal.mul_const _

/-- The Green potential with pole in the ball of a continuous density with support in the ball is
an absolutely convergent integral. -/
private lemma integrable_ballGreenKernel_mul_density (hd : d ≠ 0) {g : Space d → ℝ}
    (hg : Continuous g) (hsupp : tsupport g ⊆ ball 0 1) {x : Space d} (hx : ‖x‖ < 1) :
    Integrable fun y ↦ ballGreenKernel d x y * g y := by
  have : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero hd)
  have hgs := HasCompactSupport.of_tsupport_subset_ball hsupp
  obtain ⟨C, hC⟩ := exists_abs_ballGreenKernel_le d
  have hN : Integrable fun y ↦ newtonianKernel d (x - y) * g y := by
    simpa using (hgs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (locallyIntegrable_newtonianKernel d) hg x).integrable_swap
  have hm : Measurable fun y ↦ ballGreenKernel d x y * g y :=
    ((measurable_ballGreenKernel d).comp measurable_prodMk_left).mul hg.measurable
  refine (hN.norm.add ((hg.integrable_of_hasCompactSupport hgs).norm.const_mul C)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) x)] with y hy
  change _ ≤ ‖newtonianKernel d (x - y) * g y‖ + C * ‖g y‖
  rcases eq_or_ne (g y) 0 with h0 | h0
  · simp [h0]
  rw [norm_mul, norm_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (hC x (mem_ball_zero_iff.2 hx) y (hsupp (subset_tsupport _ h0)) (Ne.symm hy)) (norm_nonneg _)

/-- A point of a Whitney cube and a point of its fat cube are near in comparison with their
distances to the sphere, so the Green kernel is at least a multiple of the Newtonian kernel. -/
private lemma mul_inv_pow_le_ballGreenKernel_of_mem_fatCube (hd : d ≠ 0) (hW : IsWhitney a ℓ)
    {c : ℝ}
    (hcN : ∀ x y : Space d, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y →
      ‖x - y‖ ≤ 2 * (√d + 1) * (1 - ‖x‖) → ‖x - y‖ ≤ 2 * (√d + 1) * (1 - ‖y‖) →
      c * (‖x - y‖ ^ (d - 2))⁻¹ ≤ ballGreenKernel d x y)
    {k : ℕ} {x y : Space d} (hx : x ∈ cube (a k) (ℓ k)) (hy : y ∈ fatCube (a k) (ℓ k))
    (hxy : x ≠ y) : c * (‖x - y‖ ^ (d - 2))⁻¹ ≤ ballGreenKernel d x y := by
  have h1d : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd)
  have hl := hW.pos k
  obtain ⟨z, hz, hyz⟩ := exists_mem_cube_dist_le_of_mem_fatCube hl.le hy
  have hdist : ‖x - y‖ ≤ (√d + 1) * ℓ k := by
    have h3 := dist_le_of_mem_cube hx hz
    have h4 := dist_triangle_right x y z
    rw [← dist_eq_norm]
    linarith
  have hxl : ℓ k / 2 ≤ 1 - ‖x‖ := by
    have h5 := hW.diam_le k x hx
    have h6 := le_mul_of_one_le_left hl.le h1d
    linarith
  have hyl := (hW.half_le_one_sub_norm hd hy).1
  have hκ : ∀ u : ℝ, ℓ k / 2 ≤ u → ‖x - y‖ ≤ 2 * (√d + 1) * u := fun u hu ↦ by
    refine hdist.trans ?_
    have := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 2 * (√d + 1) by positivity)
    linarith
  exact hcN x y (mem_ball_zero_iff.1 (hW.subset_ball k hx))
    (mem_ball_zero_iff.1 (hW.fatCube_subset_ball hd k hy)) hxy (hκ _ hxl) (hκ _ hyl)

/-- At a point of a cube the Green potential of a density carried by the fat cube is at least a
multiple of its Newtonian potential. -/
private lemma le_integral_ballGreenKernel_of_one_le_potential (hd : 3 ≤ d) (hW : IsWhitney a ℓ)
    {c : ℝ} (hc : 0 < c)
    (hcN : ∀ x y : Space d, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y →
      ‖x - y‖ ≤ 2 * (√d + 1) * (1 - ‖x‖) → ‖x - y‖ ≤ 2 * (√d + 1) * (1 - ‖y‖) →
      c * (‖x - y‖ ^ (d - 2))⁻¹ ≤ ballGreenKernel d x y)
    {k : ℕ} {x : Space d} (hxQ : x ∈ cube (a k) (ℓ k)) {g : Space d → ℝ} (hg : Continuous g)
    (hg0 : ∀ y, 0 ≤ g y) (hsupp : tsupport g ⊆ fatCube (a k) (ℓ k)) (hsupp1 : tsupport g ⊆ ball 0 1)
    (hpot : 1 ≤ potential (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x) :
    c ≤ ∫ y, ballGreenKernel d x y * g y := by
  have hd0 : d ≠ 0 := by omega
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (hW.subset_ball k hxQ)
  have hfat_of : ∀ y, g y ≠ 0 → y ∈ fatCube (a k) (ℓ k) := fun y h ↦
    hsupp (subset_tsupport _ h)
  have hfat : ∀ y ∈ fatCube (a k) (ℓ k), ‖y‖ < 1 := fun y hy ↦
    mem_ball_zero_iff.1 (hW.fatCube_subset_ball hd0 k hy)
  have hint : Integrable (fun y ↦ ballGreenKernel d x y * g y) :=
    integrable_ballGreenKernel_mul_density hd0 hg hsupp1 hx1
  have hkm : Measurable fun y : Space d ↦ (edist x y ^ (d - 2))⁻¹ :=
    ((measurable_const.edist measurable_id).pow_const _).inv
  have hlow : ENNReal.ofReal c ≤ ∫⁻ y, ENNReal.ofReal (ballGreenKernel d x y * g y) := by
    calc ENNReal.ofReal c = ENNReal.ofReal c * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal c *
          potential (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x := by
          gcongr
      _ ≤ _ := by
        rw [potential, lintegral_withDensity_eq_lintegral_mul _
            hg.measurable.ennreal_ofReal hkm,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) x)] with y hy
        rw [Pi.mul_apply]
        by_cases h0 : g y = 0
        · simp [h0]
        have hxy : x ≠ y := fun h ↦ hy h.symm
        have h7 := mul_inv_pow_le_ballGreenKernel_of_mem_fatCube hd0 hW hcN hxQ (hfat_of y h0) hxy
        rw [inv_edist_pow_eq_ofReal hxy, mul_left_comm, ← ENNReal.ofReal_mul hc.le, mul_comm,
          ← ENNReal.ofReal_mul (mul_nonneg hc.le (by positivity))]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h7 (hg0 y))
  have hae : ∀ᵐ y : Space d, 0 ≤ ballGreenKernel d x y * g y := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) x)] with y hy
    by_cases h0 : g y = 0
    · simp [h0]
    exact mul_nonneg (ballGreenKernel_pos (by omega) hx1 (hfat y (hfat_of y h0)) hy).le
      (hg0 y)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae] at hlow
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hae)).1 hlow

/-- The densities of the cubes: `gₖ` is carried by the fat cube, its mass is at most a multiple of
`cap (A ∩ Qₖ) + 2⁻ᵏ`, and its Newtonian potential is at least `1` on `A ∩ Qₖ`. -/
private lemma exists_cube_densities (hd : 3 ≤ d) (hW : IsWhitney a ℓ)
    (hcl : IsOpen (ball 0 1 \ A)) :
    ∃ (C : ℝ≥0) (g : ℕ → Space d → ℝ), ∀ k, ContDiff ℝ ∞ (g k) ∧ (∀ y, 0 ≤ g k y) ∧
      tsupport (g k) ⊆ fatCube (a k) (ℓ k) ∧
      ∫⁻ y, ENNReal.ofReal (g k y) ≤
        C * ((capacity (A ∩ cube (a k) (ℓ k))).toNNReal + 2⁻¹ ^ k : ℝ≥0) ∧
      ∀ x ∈ A ∩ cube (a k) (ℓ k),
        1 ≤ potential (volume.withDensity fun y ↦ ENNReal.ofReal (g k y)) x := by
  obtain ⟨Cg, -, hg⟩ := exists_density_of_capacity_lt hd
  refine ⟨Cg, ?_⟩
  suffices h : ∀ k, ∃ g : Space d → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 ≤ g y) ∧
      tsupport g ⊆ fatCube (a k) (ℓ k) ∧
      ∫⁻ y, ENNReal.ofReal (g y) ≤
        Cg * ((capacity (A ∩ cube (a k) (ℓ k))).toNNReal + 2⁻¹ ^ k : ℝ≥0) ∧
      ∀ x ∈ A ∩ cube (a k) (ℓ k),
        1 ≤ potential (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x by
    choose g hg using h
    exact ⟨g, hg⟩
  intro k
  have hcap : capacity (A ∩ cube (a k) (ℓ k)) ≠ ⊤ :=
    (capacity_lt_top hd ((isCompact_cube _ _).isBounded.subset inter_subset_right)).ne
  refine hg (a k) (ℓ k) _ _ (hW.pos k) inter_subset_right ?_ ?_
  · have e : A ∩ cube (a k) (ℓ k) = cube (a k) (ℓ k) ∩ (ball 0 1 \ A)ᶜ := by
      ext y
      constructor
      · exact fun h ↦ ⟨h.2, fun h' ↦ h'.2 h.1⟩
      · exact fun h ↦ ⟨by_contra fun h' ↦ h.2 ⟨hW.subset_ball k h.1, h'⟩, h.1⟩
    rw [e]
    exact (isCompact_cube _ _).inter_right hcl.isClosed_compl
  · simp only [ENNReal.coe_add, ENNReal.coe_toNNReal hcap]
    exact ENNReal.lt_add_right hcap (by simp)

/-- The value at `0` of the Green potential of a density carried by a fat cube near to the sphere
is at most a multiple of `ℓₖ` times the mass of the density. -/
private lemma exists_integral_ballGreenKernel_zero_le (hd : 3 ≤ d) (hW : IsWhitney a ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (g : Space d → ℝ), Continuous g → (∀ y, 0 ≤ g y) →
      tsupport g ⊆ fatCube (a k) (ℓ k) → (∀ y ∈ fatCube (a k) (ℓ k), 1 / 2 < ‖y‖) →
      ∫ y, ballGreenKernel d 0 y * g y ≤ C * ℓ k * ∫ y, g y := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨C, hC, hK⟩ := exists_quotientKernel_le hd
  refine ⟨C * 2 ^ d * (7 * √d), by positivity, fun k g hg hg0 hsupp hk ↦ ?_⟩
  have hsupp1 : tsupport g ⊆ ball 0 1 := hsupp.trans (hW.fatCube_subset_ball hd0 k)
  have hgint : Integrable g :=
    hg.integrable_of_hasCompactSupport (.of_tsupport_subset_ball hsupp1)
  rw [← integral_const_mul]
  refine integral_mono (integrable_ballGreenKernel_mul_density hd0 hg hsupp1 (by simp))
    (hgint.const_mul _) fun y ↦ ?_
  by_cases h0 : g y = 0
  · simp [h0]
  have hyf : y ∈ fatCube (a k) (ℓ k) := hsupp (subset_tsupport _ h0)
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (hW.fatCube_subset_ball hd0 k hyf)
  have hy2 := hk y hyf
  have hy0 : (0 : Space d) ≠ y := by
    rintro rfl
    rw [norm_zero] at hy2
    linarith
  have h3 := hK 0 y (by simp) hy0
  rw [quotientKernel, ite_eq_left hy1, norm_zero, sub_zero, zero_sub, norm_neg,
    div_le_iff₀ (by linarith)] at h3
  have h4 := (hW.half_le_one_sub_norm hd0 hyf).2
  have h5 : 1 / ‖y‖ ^ d ≤ 2 ^ d := by
    rw [← one_div_pow]
    gcongr
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine mul_le_mul_of_nonneg_right (h3.trans ?_) (hg0 y)
  calc C * (1 / ‖y‖ ^ d) * (1 - ‖y‖) ≤ C * 2 ^ d * (7 * (√d * ℓ k)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h5 hC.le) h4 (by linarith) (by positivity)
    _ = _ := by ring

/-- On `|x| ≤ r` the Green potential of a density carried by a fat cube far from `0` in comparison
with `r` is at most a multiple of its value at `0`. -/
private lemma exists_integral_ballGreenKernel_le_mul_zero (hd : 3 ≤ d) (hW : IsWhitney a ℓ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (g : Space d → ℝ), Continuous g → (∀ y, 0 ≤ g y) →
      tsupport g ⊆ fatCube (a k) (ℓ k) → (∀ y ∈ fatCube (a k) (ℓ k), (1 + r) / 2 ≤ ‖y‖) →
      ∀ x : Space d, ‖x‖ ≤ r →
        ∫ y, ballGreenKernel d x y * g y ≤ C * ∫ y, ballGreenKernel d 0 y * g y := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨C, hC, hK⟩ := exists_quotientKernel_le hd
  obtain ⟨c₀, hc₀, hG0⟩ := exists_mul_one_sub_le_ballGreenKernel_zero hd
  have hr : 0 < 1 - r := by linarith
  refine ⟨C * (2 / (1 - r)) ^ d / c₀, by positivity, fun k g hg hg0 hsupp hk x hx ↦ ?_⟩
  have hx1 : ‖x‖ < 1 := hx.trans_lt hr1
  have hsupp1 : tsupport g ⊆ ball 0 1 := hsupp.trans (hW.fatCube_subset_ball hd0 k)
  rw [← integral_const_mul]
  refine integral_mono (integrable_ballGreenKernel_mul_density hd0 hg hsupp1 hx1)
    ((integrable_ballGreenKernel_mul_density hd0 hg hsupp1 (by simp)).const_mul _) fun y ↦ ?_
  by_cases h0 : g y = 0
  · simp [h0]
  have hyf : y ∈ fatCube (a k) (ℓ k) := hsupp (subset_tsupport _ h0)
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (hW.fatCube_subset_ball hd0 k hyf)
  have hy2 := hk y hyf
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hy2
    linarith
  have hdist : (1 - r) / 2 ≤ ‖x - y‖ := by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    linarith
  have hxy : x ≠ y := fun h ↦ by
    rw [h, sub_self, norm_zero] at hdist
    linarith
  have h3 := hK x y hx1 hxy
  rw [quotientKernel, ite_eq_left hy1, div_le_iff₀ (by linarith)] at h3
  have h4 := hG0 y hy1 hy0
  have h5 : (1 - ‖x‖) / ‖x - y‖ ^ d ≤ (2 / (1 - r)) ^ d := by
    have h6 : 1 / ‖x - y‖ ≤ 2 / (1 - r) := by
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by linarith) hdist) hr]
      linarith
    calc (1 - ‖x‖) / ‖x - y‖ ^ d ≤ 1 / ‖x - y‖ ^ d := by
          gcongr
          linarith [norm_nonneg x]
      _ = (1 / ‖x - y‖) ^ d := (one_div_pow _ _).symm
      _ ≤ _ := by gcongr
  have key : ballGreenKernel d x y ≤
      C * (2 / (1 - r)) ^ d / c₀ * ballGreenKernel d 0 y := by
    calc ballGreenKernel d x y ≤ C * (2 / (1 - r)) ^ d * (1 - ‖y‖) :=
          h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hC.le)
            (by linarith))
      _ = C * (2 / (1 - r)) ^ d / c₀ * (c₀ * (1 - ‖y‖)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right key (hg0 y)

/-- The Green potentials of the cubes: `pₖ ≥ 1` on `A ∩ Qₖ`, the value `pₖ(0)` is at most a
multiple of `ℓₖ cap (A ∩ Qₖ)` (up to `2⁻ᵏ`), and away from the sphere `pₖ` is controlled by
`pₖ(0)`. -/
private lemma exists_cube_potentials (hd : 3 ≤ d) (hW : IsWhitney a ℓ)
    (hcl : IsOpen (ball 0 1 \ A)) :
    ∃ p : ℕ → Space d → ℝ,
      (∀ k, ContinuousOn (p k) (closedBall 0 1) ∧ (∀ x ∈ sphere (0 : Space d) 1, p k x = 0) ∧
        (∀ x ∈ ball (0 : Space d) 1, 0 ≤ p k x) ∧ SuperharmonicOn (p k) (ball 0 1)) ∧
      (∀ k, ∀ x ∈ A ∩ cube (a k) (ℓ k), 1 ≤ p k x) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ k, (∀ y ∈ fatCube (a k) (ℓ k), 1 / 2 < ‖y‖) →
        p k 0 ≤ C * ℓ k * ((capacity (A ∩ cube (a k) (ℓ k))).toReal + 2⁻¹ ^ k)) ∧
      ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
        (∀ y ∈ fatCube (a k) (ℓ k), (1 + r) / 2 ≤ ‖y‖) → ∀ x : Space d, ‖x‖ ≤ r →
          p k x ≤ C * p k 0 := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨Cg, g, hg⟩ := exists_cube_densities hd hW hcl
  choose hgs hg0 hgsupp hgmass hgpot using hg
  have hsupp : ∀ k, tsupport (g k) ⊆ ball 0 1 := fun k ↦
    (hgsupp k).trans (hW.fatCube_subset_ball hd0 k)
  obtain ⟨c, hc, hcN⟩ := exists_mul_newtonianKernel_le hd
    (show (0 : ℝ) < 2 * (√d + 1) by positivity)
  set P : ℕ → Space d → ℝ := fun k x ↦ ∫ y, ballGreenKernel d x y * g k y with hP
  have hprop := fun k ↦ greenPotential_properties hd (contDiff_infty.1 (hgs k) 2)
    (hg0 k) (hsupp k)
  refine ⟨fun k x ↦ c⁻¹ * P k x, fun k ↦ ?_, fun k x hx ↦ ?_, ?_, fun r hr0 hr1 ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hprop k
    refine ⟨continuousOn_const.mul h1, fun x hx ↦ ?_, fun x hx ↦ ?_,
      h4.const_mul (inv_nonneg.2 hc.le)⟩
    · simp only [hP, h2 x hx, mul_zero]
    · exact mul_nonneg (inv_nonneg.2 hc.le) (h3 x hx)
  · change 1 ≤ c⁻¹ * P k x
    rw [le_inv_mul_iff₀ hc, mul_one]
    exact le_integral_ballGreenKernel_of_one_le_potential hd hW hc hcN hx.2 (hgs k).continuous
      (hg0 k) (hgsupp k) (hsupp k) (hgpot k x hx)
  · obtain ⟨C, hC, h0⟩ := exists_integral_ballGreenKernel_zero_le hd hW
    refine ⟨c⁻¹ * (C * Cg), by positivity, fun k hk ↦ ?_⟩
    have hl := hW.pos k
    have hmass : ∫ y, g k y ≤
        Cg * ((capacity (A ∩ cube (a k) (ℓ k))).toNNReal + 2⁻¹ ^ k : ℝ≥0) := by
      have hgint : Integrable (g k) := (hgs k).continuous.integrable_of_hasCompactSupport
        (.of_tsupport_subset_ball (hsupp k))
      have h2 := hgmass k
      rw [← ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ (hg0 k)),
        ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul] at h2
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    have htk : (((capacity (A ∩ cube (a k) (ℓ k))).toNNReal + 2⁻¹ ^ k : ℝ≥0) : ℝ) =
        (capacity (A ∩ cube (a k) (ℓ k))).toReal + 2⁻¹ ^ k := by
      simp [ENNReal.coe_toNNReal_eq_toReal]
    calc c⁻¹ * P k 0 ≤ c⁻¹ * (C * ℓ k * (Cg * ((capacity (A ∩ cube (a k) (ℓ k))).toNNReal +
          2⁻¹ ^ k : ℝ≥0))) := by
          refine mul_le_mul_of_nonneg_left
            ((h0 k (g k) (hgs k).continuous (hg0 k) (hgsupp k) hk).trans ?_) (inv_nonneg.2 hc.le)
          exact mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = _ := by rw [htk]; ring
  · obtain ⟨C, hC, h0⟩ := exists_integral_ballGreenKernel_le_mul_zero hd hW hr0 hr1
    refine ⟨C, hC, fun k hk x hx ↦ ?_⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (h0 k (g k) (hgs k).continuous (hg0 k) (hgsupp k) hk x hx) (inv_nonneg.2 hc.le)

/-- If the Wiener-type series is at most `M` on `T`, then the sum of `Hₖ ℓₖ cap (A ∩ Qₖ)` is
finite, where `Hₖ` is a value on `Qₖ` of the Poisson integral of the indicator of `T`. -/
private lemma summable_mul_capacity (hd : 3 ≤ d) (hW : IsWhitney a ℓ)
    {T : Set (sphere (0 : Space d) 1)} (hT : MeasurableSet T) {M : ℕ}
    (hTM : ∀ τ ∈ T, wienerSeries a ℓ A τ ≤ M) {z : ℕ → Space d}
    (hz : ∀ k, z k ∈ cube (a k) (ℓ k))
    (hz0 : ∀ k, 0 ≤ ballPoissonIntegral (T.indicator 1) (z k)) :
    Summable fun k ↦ ballPoissonIntegral (T.indicator 1) (z k) * ℓ k *
      (capacity (A ∩ cube (a k) (ℓ k))).toReal := by
  set σ := (volume : Measure (Space d)).toSphere
  set H : ℕ → ℝ := fun k ↦ ballPoissonIntegral (T.indicator 1) (z k)
  obtain ⟨C, hC⟩ := exists_poissonIntegral_le hd
  set term : ℕ → sphere (0 : Space d) 1 → ℝ≥0∞ := fun k τ ↦
    ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) *
      capacity (A ∩ cube (a k) (ℓ k)) with hterm
  have hρm := fun k ↦ measurable_infDist_sphere (cube (a k) (ℓ k))
  have htm : ∀ k, Measurable (term k) := fun k ↦
    (measurable_const.div ((hρm k).pow_const d)).ennreal_ofReal.mul_const _
  have hle : ∀ k, ENNReal.ofReal (H k * ℓ k) * capacity (A ∩ cube (a k) (ℓ k)) ≤
      C * ∫⁻ τ in T, term k τ ∂σ := by
    intro k
    have hl := hW.pos k
    have hm : Measurable fun τ : sphere (0 : Space d) 1 ↦
        ENNReal.ofReal (ℓ k / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) :=
      (measurable_const.div ((hρm k).pow_const d)).ennreal_ofReal
    have e : ∀ τ, term k τ = ENNReal.ofReal (ℓ k) *
        capacity (A ∩ cube (a k) (ℓ k)) *
        ENNReal.ofReal (ℓ k / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) := fun τ ↦ by
      simp only [hterm]
      rw [mul_right_comm, ← ENNReal.ofReal_mul hl.le, pow_two, mul_div_assoc]
    simp only [e]
    rw [lintegral_const_mul _ hm, ENNReal.ofReal_mul (hz0 k)]
    calc ENNReal.ofReal (H k) * ENNReal.ofReal (ℓ k) * capacity (A ∩ cube (a k) (ℓ k))
        ≤ (C * ∫⁻ τ in T, ENNReal.ofReal
            (ℓ k / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) ∂σ) *
            ENNReal.ofReal (ℓ k) * capacity (A ∩ cube (a k) (ℓ k)) := by
          gcongr
          exact hC a ℓ hW T hT k (z k) (hz k)
      _ = _ := by ring
  have hfin : ∑' k, ENNReal.ofReal (H k * ℓ k) * capacity (A ∩ cube (a k) (ℓ k)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun k ↦ (htm k).aemeasurable]
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ?_
      (setLIntegral_mono' (g := fun _ ↦ (M : ℝ≥0∞)) hT hTM))
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) (measure_ne_top _ _)
  refine (ENNReal.summable_toReal hfin).congr fun k ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (hz0 k) (hW.pos k).le)]

/-- Every series `∑ cₖ pₖ` with `0 ≤ cₖ ≤ Hₖ` is superharmonic in the ball, if `pₖ ≤ C_r pₖ(0)`
on `|x| ≤ r` for the cubes near to the sphere, and `∑ Hₖ pₖ(0)` converges. -/
private lemma superharmonicOn_tsum_cube_potentials (hd : d ≠ 0) (hW : IsWhitney a ℓ)
    {p : ℕ → Space d → ℝ} {H : ℕ → ℝ} (hH0 : ∀ k, 0 ≤ H k)
    (hp : ∀ k, ContinuousOn (p k) (closedBall 0 1) ∧
      (∀ x ∈ ball (0 : Space d) 1, 0 ≤ p k x) ∧ SuperharmonicOn (p k) (ball 0 1))
    (hpr : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ C : ℝ, ∀ k,
      (∀ y ∈ fatCube (a k) (ℓ k), (1 + r) / 2 ≤ ‖y‖) → ∀ x : Space d, ‖x‖ ≤ r →
        p k x ≤ C * p k 0)
    (h0sum : Summable fun k ↦ H k * p k 0) (c : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k)
    (hcH : ∀ k, c k ≤ H k) :
    SuperharmonicOn (fun x ↦ ∑' k, c k * p k x) (ball 0 1) ∧
      ∀ x ∈ ball (0 : Space d) 1, Summable fun k ↦ c k * p k x := by
  have hbd : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ v : ℕ → ℝ, Summable v ∧
      ∀ k, ∀ y ∈ closedBall (0 : Space d) r, |c k * p k y| ≤ v k := by
    intro r hr0 hr1
    obtain ⟨Cr, hr⟩ := hpr r hr0 hr1
    have hB : ∀ k, ∃ B, ∀ y ∈ closedBall (0 : Space d) 1, ‖p k y‖ ≤ B := fun k ↦
      (isCompact_closedBall _ _).exists_bound_of_continuousOn (hp k).1
    choose B hB using hB
    have hfar : ∀ᶠ k in cofinite, ∀ y ∈ fatCube (a k) (ℓ k), (1 + r) / 2 ≤ ‖y‖ :=
      (eventually_fatCube_lt_norm hW hd (by linarith)).mono fun _ h y hy ↦ (h y hy).le
    classical
    refine ⟨fun k ↦ if ∀ y ∈ fatCube (a k) (ℓ k), (1 + r) / 2 ≤ ‖y‖ then
      Cr * (H k * p k 0) else H k * B k, ?_, fun k y hy ↦ ?_⟩
    · refine (h0sum.mul_left Cr).congr_cofinite ?_
      filter_upwards [hfar] with k hk
      rw [ite_eq_left hk]
    have hy1 : y ∈ closedBall (0 : Space d) 1 := closedBall_subset_closedBall hr1.le hy
    have hyb : y ∈ ball (0 : Space d) 1 := closedBall_subset_ball hr1 hy
    have hpy := (hp k).2.1 y hyb
    rw [abs_of_nonneg (mul_nonneg (hc0 k) hpy)]
    dsimp only
    split_ifs with hk
    · calc c k * p k y ≤ H k * (Cr * p k 0) :=
            mul_le_mul (hcH k) (hr k hk y (mem_closedBall_zero_iff.1 hy)) hpy (hH0 k)
        _ = _ := by ring
    · exact mul_le_mul (hcH k) ((le_abs_self _).trans (hB k y hy1)) hpy (hH0 k)
  refine ⟨superharmonicOn_tsum isOpen_ball hd (fun k ↦ (hp k).2.2.const_mul (hc0 k))
    fun x s hs ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨r, hr, hsub⟩ :=
      exists_pos_lt_subset_ball one_pos (isClosed_closedBall (x := x) (ε := s)) hs
    obtain ⟨v, hv, hv'⟩ := hbd r hr.1.le hr.2
    exact ⟨v, hv, fun k y hy ↦ hv' k y (ball_subset_closedBall (hsub hy))⟩
  · obtain ⟨v, hv, hv'⟩ := hbd ‖x‖ (norm_nonneg _) (mem_ball_zero_iff.1 hx)
    exact .of_norm_bounded hv fun k ↦ hv' k x (mem_closedBall_zero_iff.2 le_rfl)

/-- The harmonic measure of a measurable set of the sphere takes its values in `[0, 1]`. -/
private lemma ballPoissonIntegral_indicator_mem_Icc (hd : d ≠ 0)
    {T : Set (sphere (0 : Space d) 1)} (hT : MeasurableSet T) {x : Space d} (hx : ‖x‖ < 1) :
    ballPoissonIntegral (T.indicator 1) x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ballPoissonIntegral_nonneg (indicator_nonneg fun _ _ ↦ zero_le_one) hx, ?_⟩
  refine (ballPoissonIntegral_mono ((integrable_const (1 : ℝ)).indicator hT) (integrable_const _)
    (indicator_le_self' fun _ _ ↦ zero_le_one) hx).trans_eq ?_
  exact ballPoissonIntegral_const hd hx 1

/-- The harmonic measure, at `0`, of a set of positive measure is positive. -/
private lemma ballPoissonIntegral_indicator_zero_pos {T : Set (sphere (0 : Space d) 1)}
    (hT : MeasurableSet T) (hT0 : (volume : Measure (Space d)).toSphere T ≠ 0) :
    0 < ballPoissonIntegral (T.indicator 1) (0 : Space d) := by
  have hpos : ∀ y : sphere (0 : Space d) 1, 0 < ballPoissonKernel d 0 y :=
    ballPoissonKernel_pos_on_sphere 0 (by simp)
  have hui : Integrable (T.indicator (1 : sphere (0 : Space d) 1 → ℝ))
      (volume : Measure (Space d)).toSphere := (integrable_const (1 : ℝ)).indicator hT
  rw [ballPoissonIntegral_def]
  refine (integral_pos_iff_support_of_nonneg
    (fun y ↦ mul_nonneg (hpos y).le (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    (integrable_ballPoissonKernel_mul hui)).2 ?_
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 hT0) (measure_mono fun y hy ↦ ?_)
  rw [Function.mem_support, indicator_of_mem hy]
  exact mul_ne_zero (hpos y).ne' one_ne_zero

/-- The series `∑ Hₖ pₖ(0)` converges if `∑ Hₖ ℓₖ κₖ` does, `Hₖ, ℓₖ ≤ 1`, and
`pₖ(0) ≤ C ℓₖ (κₖ + 2⁻ᵏ)` for the cubes near to the sphere. -/
private lemma summable_mul_potential_zero (hd : d ≠ 0) (hW : IsWhitney a ℓ)
    {p : ℕ → Space d → ℝ} {H κ : ℕ → ℝ} (hH0 : ∀ k, 0 ≤ H k) (hH1 : ∀ k, H k ≤ 1)
    (hl1 : ∀ k, ℓ k ≤ 1) (hp00 : ∀ k, 0 ≤ p k 0) {C : ℝ} (hC : 0 ≤ C)
    (hp0 : ∀ k, (∀ y ∈ fatCube (a k) (ℓ k), 1 / 2 < ‖y‖) →
      p k 0 ≤ C * ℓ k * (κ k + 2⁻¹ ^ k))
    (hκsum : Summable fun k ↦ H k * ℓ k * κ k) : Summable fun k ↦ H k * p k 0 := by
  have hgeo : Summable fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine .of_norm_bounded_eventually (g := fun k ↦ C * (H k * ℓ k * κ k + 2⁻¹ ^ k))
    ((hκsum.add hgeo).mul_left C) ?_
  filter_upwards [eventually_fatCube_lt_norm hW hd (ρ := 1 / 2) (by norm_num)] with k hk
  have hl := hW.pos k
  rw [Real.norm_of_nonneg (mul_nonneg (hH0 k) (hp00 k))]
  have h2 : H k * ℓ k * 2⁻¹ ^ k ≤ 2⁻¹ ^ k :=
    mul_le_of_le_one_left (by positivity)
      ((mul_le_of_le_one_left hl.le (hH1 k)).trans (hl1 k))
  calc H k * p k 0 ≤ H k * (C * ℓ k * (κ k + 2⁻¹ ^ k)) :=
        mul_le_mul_of_nonneg_left (hp0 k hk) (hH0 k)
    _ = C * (H k * ℓ k * κ k + H k * ℓ k * 2⁻¹ ^ k) := by ring
    _ ≤ _ := by gcongr

/-- A finite sum of continuous functions that vanish on the sphere is small on the spheres of
radius near to `1`. -/
private lemma exists_radius_forall_sum_mul_le (F : Finset ℕ) (H : ℕ → ℝ) {p : ℕ → Space d → ℝ}
    (hpc : ∀ k, ContinuousOn (p k) (closedBall 0 1))
    (hpz : ∀ k, ∀ x ∈ sphere (0 : Space d) 1, p k x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ θ : sphere (0 : Space d) 1,
      ∑ k ∈ F, H k * p k (r • (θ : Space d)) ≤ ε := by
  set S : Space d → ℝ := fun x ↦ ∑ k ∈ F, H k * p k x
  have hSc : ContinuousOn S (closedBall 0 1) :=
    continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul (hpc k)
  have hSz : ∀ x ∈ sphere (0 : Space d) 1, S x = 0 := fun x hx ↦
    Finset.sum_eq_zero fun k _ ↦ by rw [hpz k x hx, mul_zero]
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Space d) 1).uniformContinuousOn_of_continuous hSc) ε hε
  set r : ℝ := 1 - min (δ / 2) (1 / 2)
  have hr0 : 0 < r := by
    have := min_le_right (δ / 2) (1 / 2 : ℝ)
    linarith
  have hr1 : r < 1 := by
    have : 0 < min (δ / 2) (1 / 2 : ℝ) := lt_min (by positivity) (by norm_num)
    linarith
  refine ⟨r, hr0, hr1, fun θ ↦ ?_⟩
  have hmem : r • (θ : Space d) ∈ closedBall (0 : Space d) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul_of_nonneg hr0.le, norm_eq_of_mem_sphere θ, mul_one]
    exact hr1.le
  have h2 := hunif _ hmem θ (sphere_subset_closedBall θ.property) (by
    have : r • (θ : Space d) - θ = (r - 1) • (θ : Space d) := by module
    rw [dist_eq_norm, this, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
      Real.norm_of_nonpos (by linarith)]
    have := min_le_left (δ / 2) (1 / 2 : ℝ)
    linarith)
  rw [hSz θ θ.property, Real.dist_eq, sub_zero] at h2
  change S (r • (θ : Space d)) ≤ ε
  exact (le_abs_self _).trans h2.le

/-- If `u` is harmonic with `u 0 > 0`, the continuous functions `pₖ` vanish on the sphere, the
series `∑ cₖ pₖ` with `0 ≤ cₖ ≤ Hₖ` converge and are superharmonic, then
`∑ Hₖ pₖ < u` somewhere in the ball: compare the mean values on a sphere of radius near to `1`. -/
private lemma exists_tsum_mul_lt_harmonic (hd : d ≠ 0) {u : Space d → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1)) (hu0 : 0 < u 0)
    {p : ℕ → Space d → ℝ} {H : ℕ → ℝ} (hH0 : ∀ k, 0 ≤ H k)
    (hpc : ∀ k, ContinuousOn (p k) (closedBall 0 1))
    (hpz : ∀ k, ∀ x ∈ sphere (0 : Space d) 1, p k x = 0)
    (hser : ∀ c : ℕ → ℝ, (∀ k, 0 ≤ c k) → (∀ k, c k ≤ H k) →
      SuperharmonicOn (fun x ↦ ∑' k, c k * p k x) (ball 0 1) ∧
        ∀ x ∈ ball (0 : Space d) 1, Summable fun k ↦ c k * p k x) :
    ∃ x ∈ ball (0 : Space d) 1, ∑' k, H k * p k x < u x := by
  set σ := (volume : Measure (Space d)).toSphere
  set S : Space d → ℝ := fun x ↦ ∑' k, H k * p k x
  have hs : SuperharmonicOn S (ball 0 1) := (hser H hH0 fun _ ↦ le_rfl).1
  have huc : ContinuousOn u (ball 0 1) := fun y hy ↦
    (hu y hy).1.continuousAt.continuousWithinAt
  -- Split off finitely many terms, so that the rest is small at `0`.
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, ∑' k : {k // k ∉ F}, H k * p k 0 < u 0 / 4 :=
    ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero fun k ↦ H k * p k 0)).2 _
      (by positivity)).exists
  set c₂ : ℕ → ℝ := fun k ↦ if k ∈ F then 0 else H k with hc₂
  obtain ⟨hs₂, hs₂sum⟩ := hser c₂
    (fun k ↦ by simp only [hc₂]; split_ifs; exacts [le_rfl, hH0 k])
    (fun k ↦ by simp only [hc₂]; split_ifs; exacts [hH0 k, le_rfl])
  set S₁ : Space d → ℝ := fun x ↦ ∑ k ∈ F, H k * p k x
  set S₂ : Space d → ℝ := fun x ↦ ∑' k, c₂ k * p k x with hS₂
  have hsplit : ∀ x ∈ ball (0 : Space d) 1, S x = S₁ x + S₂ x := by
    intro x hx
    have h2 : Summable fun k ↦ if k ∈ F then H k * p k x else 0 :=
      summable_of_ne_finset_zero (s := F) fun k hk ↦ ite_eq_right hk
    have h3 : S₁ x = ∑' k, if k ∈ F then H k * p k x else 0 := by
      rw [tsum_eq_sum (s := F) fun k hk ↦ ite_eq_right hk]
      exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_left hk).symm
    rw [h3, hS₂, ← h2.tsum_add (hs₂sum x hx)]
    refine tsum_congr fun k ↦ ?_
    simp only [hc₂]
    split_ifs <;> simp
  have hS₂0 : S₂ 0 ≤ u 0 / 4 := by
    have e : S₂ 0 = ∑' k : {k // k ∉ F}, H k * p k 0 := by
      refine Eq.trans ?_ (tsum_subtype {k | k ∉ F} fun k ↦ H k * p k 0).symm
      refine tsum_congr fun k ↦ ?_
      simp only [hc₂, indicator, mem_ofPred_eq, ite_not]
      split_ifs <;> simp
    rw [e]
    exact hF.le
  obtain ⟨r, hr0, hr1, hS₁r⟩ := exists_radius_forall_sum_mul_le F H hpc hpz
    (show 0 < u 0 / 4 by positivity)
  have hS₁c : ContinuousOn S₁ (closedBall 0 1) :=
    continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul (hpc k)
  have hmem : ∀ θ : sphere (0 : Space d) 1, r • (θ : Space d) ∈ ball (0 : Space d) 1 := by
    intro θ
    rw [mem_ball_zero_iff, norm_smul_of_nonneg hr0.le, norm_eq_of_mem_sphere θ, mul_one]
    exact hr1
  -- The mean values on the sphere of radius `r`.
  have hcont : ∀ f : Space d → ℝ, ContinuousOn f (ball 0 1) →
      Integrable (fun θ : sphere (0 : Space d) 1 ↦ f (r • (θ : Space d))) σ := fun f hf ↦
    (hf.comp_continuous (continuous_subtypeVal.const_smul r) hmem).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hsub : closedBall (0 : Space d) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hmv : ∫ θ : sphere (0 : Space d) 1, u (r • (θ : Space d)) ∂σ = σ.real univ * u 0 := by
    have := (hu.mono hsub).integral_toSphere_eq (μ := volume) hr0.le
    simpa only [zero_add, smul_eq_mul] using this
  have hm₂ : ∫ θ : sphere (0 : Space d) 1, S₂ (r • (θ : Space d)) ∂σ ≤ σ.real univ * S₂ 0 := by
    have := hs₂.integral_sphere_le_of_closedBall hd hr0 hsub
    simpa only [zero_add] using this
  have hm₁ : ∫ θ : sphere (0 : Space d) 1, S₁ (r • (θ : Space d)) ∂σ ≤
      σ.real univ * (u 0 / 4) := by
    refine (integral_mono (hcont S₁ (hS₁c.mono ball_subset_closedBall)) (integrable_const _)
      hS₁r).trans_eq ?_
    rw [integral_const, smul_eq_mul]
  have hσ0 : 0 < σ.real univ := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    simp [σ, (measure_ball_pos volume (0 : Space d) one_pos).ne', hd]
  obtain ⟨θ, hθ⟩ : ∃ θ : sphere (0 : Space d) 1, S (r • (θ : Space d)) < u (r • (θ : Space d)) := by
    by_contra! hc
    have h2 := integral_mono (hcont u huc) (hcont S hs.continuousOn) hc
    have h3 : ∫ θ : sphere (0 : Space d) 1, S (r • (θ : Space d)) ∂σ =
        ∫ θ : sphere (0 : Space d) 1, S₁ (r • (θ : Space d)) ∂σ +
          ∫ θ : sphere (0 : Space d) 1, S₂ (r • (θ : Space d)) ∂σ := by
      rw [← integral_add (hcont S₁ (hS₁c.mono ball_subset_closedBall))
        (hcont S₂ hs₂.continuousOn)]
      exact integral_congr_ae (ae_of_all _ fun θ ↦ hsplit _ (hmem θ))
    rw [hmv, h3] at h2
    have h4 := mul_le_mul_of_nonneg_left hS₂0 hσ0.le
    have h5 := mul_pos hσ0 hu0
    linarith
  exact ⟨_, hmem θ, hθ⟩

/-- **Lemma 1, first half.** If the Wiener-type series of `A` is finite on a set of positive measure
of the sphere, then `A` is avoidable. -/
theorem avoidable_of_wienerSeries_lt_top (hd : 3 ≤ d) (hW : IsWhitney a ℓ) (hA : A ⊆ ball 0 1)
    (hcl : IsOpen (ball 0 1 \ A))
    (h : (volume : Measure (Space d)).toSphere {τ | wienerSeries a ℓ A τ ≠ ⊤} ≠ 0) :
    Avoidable A := by
  have hd0 : d ≠ 0 := by omega
  have h1d : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  set σ := (volume : Measure (Space d)).toSphere
  -- A set of positive measure where the series is bounded.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, σ {τ | wienerSeries a ℓ A τ ≤ M} ≠ 0 := by
    change σ (wienerSeries a ℓ A ⁻¹' {⊤}ᶜ) ≠ 0 at h
    rw [← ENNReal.iUnion_Iic_natCast, preimage_iUnion, Ne, measure_iUnion_null_iff,
      not_forall] at h
    exact h
  set T := {τ | wienerSeries a ℓ A τ ≤ M}
  have hT : MeasurableSet T :=
    measurableSet_le (measurable_wienerSeries a ℓ A) measurable_const
  -- The harmonic measure of `T`.
  set u : Space d → ℝ := ballPoissonIntegral (T.indicator 1)
  have huh : InnerProductSpace.HarmonicOnNhd u (sphere (0 : Space d) 1)ᶜ :=
    harmonicOnNhd_ballPoissonIntegral
  have hball : ball (0 : Space d) 1 ⊆ (sphere (0 : Space d) 1)ᶜ := fun y hy h' ↦
    (mem_ball.1 hy).ne (mem_sphere.1 h')
  have huc : ContinuousOn u (ball 0 1) := fun y hy ↦
    (huh y (hball hy)).1.continuousAt.continuousWithinAt
  have hu01 : ∀ x : Space d, ‖x‖ < 1 → u x ∈ Icc (0 : ℝ) 1 := fun x hx ↦
    ballPoissonIntegral_indicator_mem_Icc hd0 hT hx
  -- The suprema of the harmonic measure on the cubes.
  have hmax : ∀ k, ∃ x ∈ cube (a k) (ℓ k), IsMaxOn u (cube (a k) (ℓ k)) x := fun k ↦
    (isCompact_cube _ _).exists_isMaxOn ⟨a k, corner_mem_cube (a k) (hW.pos k).le⟩
      (huc.mono (hW.subset_ball k))
  choose z hzQ hzmax using hmax
  set H : ℕ → ℝ := fun k ↦ u (z k)
  have hz1 : ∀ k, ‖z k‖ < 1 := fun k ↦ mem_ball_zero_iff.1 (hW.subset_ball k (hzQ k))
  have hH0 : ∀ k, 0 ≤ H k := fun k ↦ (hu01 _ (hz1 k)).1
  have hH1 : ∀ k, H k ≤ 1 := fun k ↦ (hu01 _ (hz1 k)).2
  have hl1 : ∀ k, ℓ k ≤ 1 := fun k ↦ by
    have h2 := hW.diam_le k (z k) (hzQ k)
    have h3 := le_mul_of_one_le_left (hW.pos k).le h1d
    linarith [norm_nonneg (z k)]
  obtain ⟨p, hp, hpA, ⟨C0, hC0, hp0⟩, hpr⟩ := exists_cube_potentials hd hW hcl
  have hp00 : ∀ k, 0 ≤ p k 0 := fun k ↦ (hp k).2.2.1 0 (mem_ball_self one_pos)
  have h0sum : Summable fun k ↦ H k * p k 0 :=
    summable_mul_potential_zero hd0 hW hH0 hH1 hl1 hp00 hC0 hp0
      (summable_mul_capacity hd hW hT (fun τ hτ ↦ hτ) hzQ hH0)
  -- Every series `∑ cₖ pₖ` with `0 ≤ cₖ ≤ Hₖ` is superharmonic.
  have hser := superharmonicOn_tsum_cube_potentials hd0 hW (p := p) hH0
    (fun k ↦ ⟨(hp k).1, (hp k).2.2.1, (hp k).2.2.2⟩)
    (fun r hr0 hr1 ↦ (hpr r hr0 hr1).imp fun _ h ↦ h.2) h0sum
  obtain ⟨hs, hssum⟩ := hser H hH0 fun _ ↦ le_rfl
  set S : Space d → ℝ := fun x ↦ ∑' k, H k * p k x
  have hS0 : ∀ x ∈ ball (0 : Space d) 1, 0 ≤ S x := fun x hx ↦
    tsum_nonneg fun k ↦ mul_nonneg (hH0 k) ((hp k).2.2.1 x hx)
  have hv : SuperharmonicOn (fun x ↦ S x + -u x + 1) (ball 0 1) :=
    (hs.add ((huh.mono hball).neg.superharmonicOn) isOpen_ball).add_const isOpen_ball 1
  refine SuperharmonicOn.avoidable hA hv (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
  · have h2 := (hu01 x (mem_ball_zero_iff.1 hx)).2
    have h3 := hS0 x hx
    linarith
  · have hxb := hA hx
    rw [← hW.iUnion_eq] at hxb
    obtain ⟨k, hk⟩ := mem_iUnion.1 hxb
    have h2 : H k * p k x ≤ S x :=
      (hssum x (hA hx)).le_tsum k fun j _ ↦ mul_nonneg (hH0 j) ((hp j).2.2.1 x (hA hx))
    have h3 : H k ≤ H k * p k x := le_mul_of_one_le_right (hH0 k) (hpA k x ⟨hx, hk⟩)
    have h4 : u x ≤ H k := hzmax k hk
    linarith
  -- The function is less than `1` somewhere.
  obtain ⟨x, hx, hSu⟩ := exists_tsum_mul_lt_harmonic hd0 (huh.mono hball)
    (ballPoissonIntegral_indicator_zero_pos hT hM) hH0 (fun k ↦ (hp k).1) (fun k ↦ (hp k).2.1)
    hser
  change S x < u x at hSu
  exact ⟨x, hx, by linarith⟩

end PD
