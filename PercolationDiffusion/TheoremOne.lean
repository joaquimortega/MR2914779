/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.LemmaOne
public import PercolationDiffusion.PropositionOne
public import PercolationDiffusion.RandomSeries
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Theorem 1 and Corollary 1

Percolation diffusion occurs if and only if the Poisson balayage (9) is finite on a set of positive
measure of the sphere, and then the archipelago is avoidable with probability `1` (`theorem1`,
Theorem 1 of the paper; `theorem1_bounded` is its second formulation). In the radial case the
condition is the integral (10) (`corollary1`); Lundh's case is (11) (`corollary1_lundh`). The last
theorem is the remark on (12). Theorem 1 combines Lemma 1, applied to the realisations of the
archipelago, with Proposition 1 and Lemmas 2 and 4 by Fubini's theorem.
Blueprint: `blueprint/M10_TheoremOne.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Space d)}
  {φ ν : Space d → ℝ}

/-- The balayage is a measurable function on the sphere. -/
theorem measurable_balayage (h : Admissible φ ν) : Measurable (balayage φ ν) := by
  unfold balayage
  refine Measurable.lintegral_prod_right' (f := fun p : sphere (0 : Space d) 1 × Space d ↦
    ENNReal.ofReal ((1 - ‖p.2‖ ^ 2) ^ 2 / ‖p.2 - p.1‖ ^ d * φ p.2 ^ (d - 2) * ν p.2)) ?_
  have h1 : Measurable fun p : sphere (0 : Space d) 1 × Space d ↦ φ p.2 :=
    h.measurable_radius.comp measurable_snd
  have h2 : Measurable fun p : sphere (0 : Space d) 1 × Space d ↦ ν p.2 :=
    h.measurable_intensity.comp measurable_snd
  have h3 : Measurable fun p : sphere (0 : Space d) 1 × Space d ↦ ‖p.2‖ := measurable_snd.norm
  have h4 : Measurable fun p : sphere (0 : Space d) 1 × Space d ↦ ‖p.2 - (p.1 : Space d)‖ :=
    (measurable_snd.sub (measurable_subtypeVal.comp measurable_fst)).norm
  exact (((((measurable_const.sub (h3.pow_const 2)).pow_const 2).div (h4.pow_const d)).mul
    (h1.pow_const (d - 2))).mul h2).ennreal_ofReal

/-- A jointly measurable version of the random series `W(A_𝒫, τ)`, and the properties of the
realisations that Lemma 1 needs. -/
private theorem exists_measurable_version (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) {a : ℕ → Space d} {ℓ : ℕ → ℝ}
    (hW : IsWhitney a ℓ) (hd : 3 ≤ d) :
    ∃ W : Ω → sphere (0 : Space d) 1 → ℝ≥0∞, Measurable (Function.uncurry W) ∧
      ∀ᵐ ω ∂P, (∀ τ, W ω τ = wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ) ∧
        (Avoidable (archipelago (ball 0 1) φ (N ω)) ↔
          (volume : Measure (Space d)).toSphere {τ | W ω τ ≠ ∞} ≠ 0) := by
  have := sigmaFinite_intensity (ball (0 : Space d) 1) ν
  have hY (k : ℕ) := aemeasurable_capacity h hN (isCompact_cube (a k) (ℓ k)) (hW.subset_ball k)
  let Y : ℕ → Ω → ℝ≥0∞ := fun k ↦ (hY k).mk _
  let W : Ω → sphere (0 : Space d) 1 → ℝ≥0∞ := fun ω τ ↦
    ∑' k, ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) * Y k ω
  refine ⟨W, ?_, ?_⟩
  · refine Measurable.tsum fun k ↦ Measurable.mul ?_ ((hY k).measurable_mk.comp measurable_fst)
    have : Measurable fun p : Ω × sphere (0 : Space d) 1 ↦
        infDist (p.2 : Space d) (cube (a k) (ℓ k)) :=
      (continuous_infDist_pt _).measurable.comp (measurable_subtypeVal.comp measurable_snd)
    fun_prop
  have hae : ∀ᵐ ω ∂P, ∀ k,
      capacity (archipelago (ball 0 1) φ (N ω) ∩ cube (a k) (ℓ k)) = Y k ω :=
    ae_all_iff.2 fun k ↦ (hY k).ae_eq_mk
  filter_upwards [hae, hN.ae_isRegularIn isOpen_ball fun K hK hc ↦ h.intensity_lt_top hK hc]
    with ω hω hreg
  have heq (τ : sphere (0 : Space d) 1) :
      W ω τ = wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ :=
    tsum_congr fun k ↦ by rw [hω k]
  refine ⟨heq, ?_⟩
  simp only [heq]
  exact lemma1 hd hW (h.archipelago_subset _) (h.isOpen_diff_archipelago hreg)

/-- The first half of Theorem 1: if the balayage is finite on a set of positive measure of the
sphere, the archipelago is avoidable with probability `1`. -/
theorem ae_avoidable_of_balayage (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν))
    (hb : (volume : Measure (Space d)).toSphere {τ | balayage φ ν τ ≠ ∞} ≠ 0) :
    ∀ᵐ ω ∂P, Avoidable (archipelago (ball 0 1) φ (N ω)) := by
  have := hN.isProbabilityMeasure
  obtain ⟨a, ℓ, hW⟩ := exists_isWhitney (d := d) (by omega)
  obtain ⟨W, hWm, hae⟩ := exists_measurable_version h hN hW hd
  obtain ⟨C, -, hC⟩ := proposition1.{u_1} hd h
  set σ := (volume : Measure (Space d)).toSphere
  set T := {τ | balayage φ ν τ ≠ ∞}
  have hT : MeasurableSet T := (measurable_balayage h (measurableSet_singleton ∞)).compl
  have h1 : ∀ᵐ τ ∂σ.restrict T, ∀ᵐ ω ∂P, W ω τ ≠ ∞ := by
    filter_upwards [ae_restrict_mem hT] with τ hτ
    have hfin : ∫⁻ ω, wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ∂P ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hτ) (hC a ℓ hW P N hN τ).1
    have hcongr : ∀ᵐ ω ∂P, W ω τ = wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ :=
      hae.mono fun ω hω ↦ hω.1 τ
    have hm : Measurable fun ω ↦ W ω τ := hWm.comp measurable_prodMk_right
    rw [← lintegral_congr_ae hcongr] at hfin
    exact (ae_lt_top hm hfin).mono fun ω hω ↦ hω.ne
  have h2 : ∀ᵐ ω ∂P, ∀ᵐ τ ∂σ.restrict T, W ω τ ≠ ∞ :=
    (Measure.ae_ae_comm (p := fun ω τ ↦ W ω τ ≠ ∞)
      (hWm (measurableSet_singleton ∞)).compl).2 h1
  filter_upwards [h2, hae] with ω hω hω'
  have := ae_restrict_neBot.2 hb
  exact hω'.2.2 (frequently_ae_iff.1
    (hω.frequently.filter_mono (ae_mono Measure.restrict_le_self)))

/-- The second half of Theorem 1: percolation diffusion implies that the balayage is finite on a set
of positive measure. -/
theorem PercolationDiffusion.balayage_ne_top (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) (hp : PercolationDiffusion P N φ) :
    (volume : Measure (Space d)).toSphere {τ | balayage φ ν τ ≠ ∞} ≠ 0 := by
  have := hN.isProbabilityMeasure
  obtain ⟨a, ℓ, hW⟩ := exists_isWhitney (d := d) (by omega)
  obtain ⟨W, hWm, hae⟩ := exists_measurable_version h hN hW hd
  obtain ⟨C, -, hC⟩ := proposition1.{u_1} hd h
  set σ := (volume : Measure (Space d)).toSphere
  intro h0
  have h1 : ∀ᵐ τ ∂σ, ∀ᵐ ω ∂P, ¬ W ω τ ≠ ∞ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with τ hτ
    have htop : balayage φ ν τ = ∞ := not_not.1 hτ
    have hcongr : ∀ᵐ ω ∂P, W ω τ = wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ :=
      hae.mono fun ω hω ↦ hω.1 τ
    have hm : MeasurableSet {ω | W ω τ ≠ ∞} :=
      ((hWm.comp measurable_prodMk_right) (measurableSet_singleton ∞)).compl
    have hset : {ω | wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ≠ ∞} =ᵐ[P]
        {ω | W ω τ ≠ ∞} := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [hcongr] with ω hω
      simp only [hω]
    have hzero : P {ω | W ω τ ≠ ∞} = 0 := by
      rw [← measure_congr hset]
      refine (lemma2 hd h hN hW τ).resolve_right fun h1 ↦ ?_
      rw [measure_congr hset] at h1
      have h2 : ∀ᵐ ω ∂P, W ω τ ≠ ∞ := (mem_ae_iff_prob_eq_one hm).2 h1
      have h3 := (lemma4 hd h hN hW τ).2 (by
        filter_upwards [h2, hcongr] with ω h4 h5
        rwa [← h5])
      have h4 := (hC a ℓ hW P N hN τ).2
      rw [htop] at h4
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top h3 (top_le_iff.1 h4)
    exact measure_eq_zero_iff_ae_notMem.1 hzero
  have h2 : ∀ᵐ ω ∂P, ∀ᵐ τ ∂σ, ¬ W ω τ ≠ ∞ :=
    (Measure.ae_ae_comm (p := fun ω τ ↦ ¬ W ω τ ≠ ∞)
      (hWm (measurableSet_singleton ∞)).compl.compl).2 h1
  refine hp (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [h2, hae] with ω hω hω' hav
  exact hω'.2.1 hav (measure_eq_zero_iff_ae_notMem.2 hω)

/-- **Theorem 1.** Suppose that (5), (6) and (7) hold. Percolation diffusion occurs if and only if
the balayage (9) is finite for a set of points `τ` of positive measure on the sphere. Furthermore,
in the case of percolation diffusion the random archipelago is avoidable with probability `1`. -/
theorem theorem1 (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) :
    (PercolationDiffusion P N φ ↔
        (volume : Measure (Space d)).toSphere {τ | balayage φ ν τ ≠ ∞} ≠ 0) ∧
      (PercolationDiffusion P N φ → ∀ᵐ ω ∂P, Avoidable (archipelago (ball 0 1) φ (N ω))) := by
  have := hN.isProbabilityMeasure
  refine ⟨⟨fun hp ↦ hp.balayage_ne_top hd h hN, fun hb ↦ ?_⟩,
    fun hp ↦ ae_avoidable_of_balayage hd h hN (hp.balayage_ne_top hd h hN)⟩
  have h1 := ae_avoidable_of_balayage hd h hN hb
  intro h0
  have h2 : ∀ᵐ _ ∂P, False := by
    filter_upwards [h1, measure_eq_zero_iff_ae_notMem.1 h0] with ω ha hb using hb ha
  simp [IsProbabilityMeasure.ne_zero] at h2

/-- The second formulation of Theorem 1: percolation diffusion occurs if and only if the balayage is
*bounded* on a set of positive measure. -/
theorem theorem1_bounded (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) :
    PercolationDiffusion P N φ ↔
      ∃ (T : Set (sphere (0 : Space d) 1)) (M : ℝ≥0), MeasurableSet T ∧
        (volume : Measure (Space d)).toSphere T ≠ 0 ∧ ∀ τ ∈ T, balayage φ ν τ ≤ M := by
  rw [(theorem1 hd h hN).1]
  constructor
  · intro hb
    change (volume : Measure (Space d)).toSphere (balayage φ ν ⁻¹' {∞}ᶜ) ≠ 0 at hb
    rw [← ENNReal.iUnion_Iic_natCast, preimage_iUnion, Ne, measure_iUnion_null_iff,
      not_forall] at hb
    obtain ⟨n, hn⟩ := hb
    exact ⟨_, n, measurable_balayage h measurableSet_Iic, hn, fun τ hτ ↦ by simpa using hτ⟩
  · rintro ⟨T, M, -, hT, hM⟩
    refine fun h0 ↦ hT (measure_mono_null (fun τ hτ ↦ ?_) h0)
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hM τ hτ)

/-- Integration over the unit ball in polar coordinates. -/
private theorem lintegral_ball_eq_polar (hd : d ≠ 0) {F : Space d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in ball (0 : Space d) 1, F x = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (d - 1)) *
      ∫⁻ ξ : sphere (0 : Space d) 1, F (t • (ξ : Space d)) ∂(volume : Measure (Space d)).toSphere
    := by
  have : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero hd)
  have hm : Measurable fun p : sphere (0 : Space d) 1 × ℝ ↦
      ENNReal.ofReal (p.2 ^ (d - 1)) * F (p.2 • (p.1 : Space d)) :=
    (measurable_snd.pow_const _).ennreal_ofReal.mul
      (hF.comp (measurable_snd.smul (measurable_subtypeVal.comp measurable_fst)))
  have hray (ξ : sphere (0 : Space d) 1) :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (Module.finrank ℝ (Space d) - 1)) *
        (ball (0 : Space d) 1).indicator F (t • (ξ : Space d)) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (d - 1)) * F (t • (ξ : Space d)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo,
      finrank_euclideanSpace_fin]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : 0 < t
    swap
    · simp [ht]
    have hn : ‖t • (ξ : Space d)‖ = t := by
      rw [norm_smul_of_nonneg ht.le, norm_eq_of_mem_sphere, mul_one]
    by_cases ht1 : t < 1 <;> simp [indicator, ht, ht1, hn]
  rw [← lintegral_indicator measurableSet_ball,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (μ := volume) (hF.indicator measurableSet_ball)]
  simp only [hray]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_congr fun t ↦ lintegral_const_mul _
    (hF.comp (measurable_subtypeVal.const_smul t))

/-- The area of the unit sphere, `d` times the volume of the unit ball, is positive. -/
private lemma natCast_mul_volume_real_ball_pos (hd : d ≠ 0) :
    0 < (d : ℝ) * volume.real (ball (0 : Space d) 1) :=
  mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hd)
    (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)

/-- Radial functions that satisfy the assumptions are nonnegative on `(0, 1)`. -/
private lemma radial_nonneg {φ₀ ν₀ : ℝ → ℝ}
    (h : Admissible (fun x : Space d ↦ φ₀ ‖x‖) fun x ↦ ν₀ ‖x‖) (τ : sphere (0 : Space d) 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 ≤ φ₀ t ∧ 0 ≤ ν₀ t := by
  have hn : ‖t • (τ : Space d)‖ = t := by
    rw [norm_smul_of_nonneg ht.1.le, norm_eq_of_mem_sphere, mul_one]
  have hmem : t • (τ : Space d) ∈ ball (0 : Space d) 1 := by
    rw [mem_ball_zero_iff, hn]; exact ht.2
  have h1 := (h.radius_pos _ hmem).le
  have h2 := h.intensity_nonneg _ hmem
  simp only [hn] at h1 h2
  exact ⟨h1, h2⟩

/-- The balayage of radial functions is a one-dimensional integral. -/
private lemma balayage_radial_eq (hd : d ≠ 0) {φ₀ ν₀ : ℝ → ℝ}
    (h : Admissible (fun x : Space d ↦ φ₀ ‖x‖) fun x ↦ ν₀ ‖x‖) (τ : sphere (0 : Space d) 1) :
    balayage (fun x : Space d ↦ φ₀ ‖x‖) (fun x ↦ ν₀ ‖x‖) τ =
      ENNReal.ofReal (d * volume.real (ball (0 : Space d) 1)) *
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (t ^ (d - 1) * ((1 - t ^ 2) * φ₀ t ^ (d - 2) * ν₀ t)) := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  set σ := (volume : Measure (Space d)).toSphere
  set κ : ℝ := d * volume.real (ball (0 : Space d) 1) with hκ
  have hκ0 : 0 < κ := natCast_mul_volume_real_ball_pos hd
  have hτ : ‖(τ : Space d)‖ = 1 := norm_eq_of_mem_sphere τ
  have hnt {t : ℝ} (ht : 0 ≤ t) {ξ : Space d} (hξ : ‖ξ‖ = 1) : ‖t • ξ‖ = t := by
    rw [norm_smul_of_nonneg ht, hξ, mul_one]
  have hFm : Measurable fun x : Space d ↦ ENNReal.ofReal
      ((1 - ‖x‖ ^ 2) ^ 2 / ‖x - τ‖ ^ d * φ₀ ‖x‖ ^ (d - 2) * ν₀ ‖x‖) := by
    have h1 := h.measurable_radius
    have h2 := h.measurable_intensity
    have h3 : Measurable fun x : Space d ↦ ‖x - (τ : Space d)‖ :=
      (measurable_id.sub_const _).norm
    exact ((((measurable_const.sub (measurable_norm.pow_const 2)).pow_const 2).div
      (h3.pow_const d)).mul (h1.pow_const (d - 2))).mul h2 |>.ennreal_ofReal
  rw [balayage, lintegral_ball_eq_polar hd hFm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  obtain ⟨hφt, hνt⟩ := radial_nonneg h τ ht
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  set c := κ * ((1 - t ^ 2) * φ₀ t ^ (d - 2) * ν₀ t) with hc
  have hc0 : 0 ≤ c := by positivity
  have hx : ‖t • (τ : Space d)‖ < 1 := by rw [hnt ht.1.le hτ]; exact ht.2
  have hint : ∫ ξ : sphere (0 : Space d) 1,
      TauCeti.ballPoissonKernel d (t • (τ : Space d)) ξ ∂σ = 1 :=
    TauCeti.integral_ballPoissonKernel hd hx
  have hker (ξ : sphere (0 : Space d) 1) :
      0 ≤ TauCeti.ballPoissonKernel d (t • (τ : Space d)) ξ := by
    rw [TauCeti.ballPoissonKernel_def]
    refine div_nonneg ?_ (by positivity)
    rw [hnt ht.1.le hτ]; exact ht2
  have hinner : ∫⁻ ξ : sphere (0 : Space d) 1, ENNReal.ofReal
      ((1 - ‖t • (ξ : Space d)‖ ^ 2) ^ 2 / ‖t • (ξ : Space d) - τ‖ ^ d *
        φ₀ ‖t • (ξ : Space d)‖ ^ (d - 2) * ν₀ ‖t • (ξ : Space d)‖) ∂σ = ENNReal.ofReal c := by
    have heq (ξ : sphere (0 : Space d) 1) :
        (1 - ‖t • (ξ : Space d)‖ ^ 2) ^ 2 / ‖t • (ξ : Space d) - τ‖ ^ d *
          φ₀ ‖t • (ξ : Space d)‖ ^ (d - 2) * ν₀ ‖t • (ξ : Space d)‖ =
        c * TauCeti.ballPoissonKernel d (t • (τ : Space d)) ξ := by
      have hξ : ‖(ξ : Space d)‖ = 1 := norm_eq_of_mem_sphere ξ
      have hsym : ‖t • (ξ : Space d) - τ‖ = ‖t • (τ : Space d) - ξ‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [norm_sub_sq_real, norm_sub_sq_real, hnt ht.1.le hξ, hnt ht.1.le hτ, hξ, hτ,
          real_inner_smul_left, real_inner_smul_left, real_inner_comm]
      rw [TauCeti.ballPoissonKernel_def, hnt ht.1.le hξ, hnt ht.1.le hτ, hsym, hc, hκ]
      have hV : volume.real (ball (0 : Space d) 1) ≠ 0 := fun h0 ↦
        hκ0.ne' (by rw [hκ, h0, mul_zero])
      field_simp
    simp only [heq, ENNReal.ofReal_mul hc0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_integral_ne_zero (by rw [hint]; exact one_ne_zero))
        (ae_of_all _ hker), hint, ENNReal.ofReal_one, mul_one]
  rw [hinner, ← ENNReal.ofReal_mul (pow_nonneg ht.1.le _), ← ENNReal.ofReal_mul hκ0.le, hc]
  congr 1
  ring

/-- For `f ≥ 0`, bounded near `0`, the integrals of `t^(d-1) (1 - t²) f` and of `(1 - t) f` over
`(0, 1)` are finite at the same time. -/
private lemma lintegral_radial_ne_top_iff (n : ℕ) {f : ℝ → ℝ} (hf : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f t)
    {M : ℝ} (hM : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), f t ≤ M) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ n * ((1 - t ^ 2) * f t)) ≠ ∞ ↔
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) * f t) ≠ ∞ := by
  constructor
  · intro hJ
    have hsmall : ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal ((1 - t) * f t) ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal M) ?_
        (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_)
      · rw [setLIntegral_const]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioc_lt_top.ne
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
      exact (mul_le_of_le_one_left (hf t ht') (by linarith [ht.1])).trans (hM t ht)
    have hlarge : ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - t) * f t) ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.ofReal_ne_top (r := 2 ^ n)) hJ) ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_)
        (lintegral_mono_set (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2)))
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 ≤ 2 ^ n * t ^ n := by
        rw [← mul_pow]; exact one_le_pow₀ (by linarith [ht.1])
      have h2 : 1 - t ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      have h3 : 0 ≤ 1 - t := by linarith [ht.2]
      have h4 := hf t ht'
      calc (1 - t) * f t = 1 * ((1 - t) * f t) := (one_mul _).symm
        _ ≤ (2 ^ n * t ^ n) * ((1 - t ^ 2) * f t) := by gcongr
        _ = 2 ^ n * (t ^ n * ((1 - t ^ 2) * f t)) := by ring
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hsmall, hlarge⟩) ?_
    rw [← Ioc_union_Ioo_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    exact lintegral_union_le _ _ _
  · intro hI
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hI) ?_
    rw [← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : t ^ n ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    have h2 : 1 - t ^ 2 ≤ 2 * (1 - t) := by nlinarith [ht.1, ht.2]
    have h3 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h4 := hf t ht
    calc t ^ n * ((1 - t ^ 2) * f t) ≤ 1 * (2 * (1 - t) * f t) := by gcongr
      _ = 2 * ((1 - t) * f t) := by ring

/-- For radial functions the balayage is comparable with the integral (10). -/
theorem balayage_radial_ne_top_iff (hd : 3 ≤ d) {φ₀ ν₀ : ℝ → ℝ}
    (h : Admissible (fun x : Space d ↦ φ₀ ‖x‖) fun x ↦ ν₀ ‖x‖) (τ : sphere (0 : Space d) 1) :
    balayage (fun x : Space d ↦ φ₀ ‖x‖) (fun x ↦ ν₀ ‖x‖) τ ≠ ∞ ↔
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) * φ₀ t ^ (d - 2) * ν₀ t) ≠ ∞ := by
  have hd0 : d ≠ 0 := by omega
  have hmul {J : ℝ≥0∞} :
      ENNReal.ofReal (d * volume.real (ball (0 : Space d) 1)) * J ≠ ∞ ↔ J ≠ ∞ := by
    refine ⟨fun h1 h2 ↦ h1 ?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top⟩
    rw [h2, ENNReal.mul_top (ENNReal.ofReal_pos.2 (natCast_mul_volume_real_ball_pos hd0)).ne']
  -- Near `0` the functions are bounded.
  obtain ⟨C, -, hC⟩ := h.exists_comparable 1
  have hM : ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
      φ₀ t ^ (d - 2) * ν₀ t ≤ (C * φ₀ 0) ^ (d - 2) * (C * ν₀ 0) := by
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have hy : ‖t • (τ : Space d)‖ = t := by
      rw [norm_smul_of_nonneg ht.1.le, norm_eq_of_mem_sphere, mul_one]
    have hcomp := hC 0 (mem_ball_self one_pos) (t • (τ : Space d))
      (by rw [mem_ball_zero_iff, hy]; exact ht'.2)
      (by rw [dist_zero_left, hy, norm_zero]; linarith [ht'.2])
      (by rw [dist_zero_left, hy]; linarith [ht.2])
    simp only [hy, norm_zero] at hcomp
    obtain ⟨h1, h2⟩ := radial_nonneg h τ ht'
    exact mul_le_mul (pow_le_pow_left₀ h1 hcomp.1 _) hcomp.2 h2 (pow_nonneg (h1.trans hcomp.1) _)
  rw [balayage_radial_eq hd0 h τ, hmul]
  simp only [mul_assoc]
  exact lintegral_radial_ne_top_iff (d - 1) (f := fun t ↦ φ₀ t ^ (d - 2) * ν₀ t)
    (fun t ht ↦ mul_nonneg (pow_nonneg (radial_nonneg h τ ht).1 _) (radial_nonneg h τ ht).2) hM

/-- **Corollary 1.** If `φ` and `ν` are radial, percolation diffusion occurs if and only if
`∫₀¹ (1 - t) φ(t)^(d-2) ν(t) dt < ∞`. -/
theorem corollary1 (hd : 3 ≤ d) {φ₀ ν₀ : ℝ → ℝ}
    (h : Admissible (fun x : Space d ↦ φ₀ ‖x‖) fun x ↦ ν₀ ‖x‖)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) fun x ↦ ν₀ ‖x‖)) :
    PercolationDiffusion P N (fun x ↦ φ₀ ‖x‖) ↔
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) * φ₀ t ^ (d - 2) * ν₀ t) ≠ ∞ := by
  rw [(theorem1 hd h hN).1]
  have hb := balayage_radial_ne_top_iff hd h
  simp only [hb]
  by_cases hI : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) * φ₀ t ^ (d - 2) * ν₀ t) = ∞
  · simp [hI]
  · have : NeZero d := ⟨by omega⟩
    have : Nontrivial (Space d) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    simp [hI, NeZero.ne, (measure_ball_pos volume (0 : Space d) one_pos).ne']

/-- **Lundh's theorem**, the case `φ(t) = c (1 - t)` of Corollary 1: the condition is (11). -/
theorem corollary1_lundh (hd : 3 ≤ d) {c : ℝ} {ν₀ : ℝ → ℝ}
    (h : Admissible (fun x : Space d ↦ c * (1 - ‖x‖)) fun x ↦ ν₀ ‖x‖)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) fun x ↦ ν₀ ‖x‖)) :
    PercolationDiffusion P N (fun x ↦ c * (1 - ‖x‖)) ↔
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ (d - 1) * ν₀ t) ≠ ∞ := by
  have hc : 0 < c := by simpa using h.radius_pos 0 (mem_ball_self one_pos)
  rw [corollary1 (φ₀ := fun t ↦ c * (1 - t)) hd h hN]
  have heq : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) * (c * (1 - t)) ^ (d - 2) * ν₀ t)
      = ENNReal.ofReal (c ^ (d - 2)) *
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ (d - 1) * ν₀ t) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_pow,
      show d - 1 = (d - 2) + 1 by omega, pow_succ]
    congr 1
    ring
  have hne : ENNReal.ofReal (c ^ (d - 2)) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hc _)).ne'
  rw [heq, not_iff_not]
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ by rw [h1, ENNReal.mul_top hne]⟩
  by_contra h2
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2 h1

/-- The radius `c (1 - |x|)` and the intensity `(1 - |x|)^(1-d)` satisfy the assumptions. -/
private lemma admissible_inv_pow (hd : 3 ≤ d) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    Admissible (fun x : Space d ↦ c * (1 - ‖x‖)) fun x ↦ ((1 - ‖x‖) ^ (d - 1))⁻¹ := by
  have hδ {x : Space d} (hx : x ∈ ball (0 : Space d) 1) : 0 < 1 - ‖x‖ := by
    rw [mem_ball_zero_iff] at hx; linarith
  refine ⟨by fun_prop, by fun_prop, fun x hx ↦ mul_pos hc (hδ hx),
    fun x hx ↦ inv_nonneg.2 (pow_nonneg (hδ hx).le _), ?_, ?_, ?_⟩
  · have h2 : (1 : ℝ) < 2 ^ d := one_lt_pow₀ one_lt_two (by omega)
    refine ⟨2 ^ d, h2, fun x hx y hy ↦ ?_⟩
    have hx' := hδ hx
    rw [mem_ball, dist_eq_norm] at hy
    have h3 := abs_norm_sub_norm_le y x
    have h4 := abs_le.1 (h3.trans hy.le)
    have : (1 - ‖x‖) / 2 ≤ 1 - ‖y‖ := by linarith [h4.2]
    have hhi : 1 - ‖y‖ ≤ 2 * (1 - ‖x‖) := by linarith [h4.1]
    have hy' : 0 < 1 - ‖y‖ := by linarith
    have h2d : (2 : ℝ) ≤ 2 ^ d := le_self_pow₀ one_le_two (by omega)
    have hpow : (2 : ℝ) ^ (d - 1) ≤ 2 ^ d := pow_le_pow_right₀ one_le_two (by omega)
    have hA : (1 - ‖y‖) ^ (d - 1) ≤ 2 ^ d * (1 - ‖x‖) ^ (d - 1) := by
      refine (pow_le_pow_left₀ hy'.le hhi _).trans ?_
      rw [mul_pow]; gcongr
    have hB : (1 - ‖x‖) ^ (d - 1) ≤ 2 ^ d * (1 - ‖y‖) ^ (d - 1) := by
      refine (pow_le_pow_left₀ hx'.le (by linarith : 1 - ‖x‖ ≤ 2 * (1 - ‖y‖)) _).trans ?_
      rw [mul_pow]; gcongr
    have hP : 0 < (1 - ‖x‖) ^ (d - 1) := pow_pos hx' _
    have hQ : 0 < (1 - ‖y‖) ^ (d - 1) := pow_pos hy' _
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [one_div, inv_mul_le_iff₀ (by positivity), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      nlinarith
    · rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      nlinarith
    · rw [one_div, ← mul_inv]
      exact inv_anti₀ hQ hA
    · rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hQ hP, one_mul]
      exact hB
  · refine ⟨c, hc1, fun x hx ↦ ?_⟩
    rw [mul_div_assoc, div_self (hδ hx).ne', mul_one]
  · refine Asymptotics.IsBigO.of_bound (c ^ (d - 2)) ?_
    have hev : ∀ᶠ x : Space d in comap norm (𝓝[<] 1), ‖x‖ ∈ Ioo (0 : ℝ) 1 :=
      tendsto_comap.eventually (Ioo_mem_nhdsLT one_pos)
    filter_upwards [hev] with x hx
    have h1 : 0 < 1 - ‖x‖ := by linarith [hx.2]
    have h2 : 1 ≤ 1 / (1 - ‖x‖) := by
      rw [le_div_iff₀ h1]; linarith [hx.1]
    have heq : (1 - ‖x‖) * (c * (1 - ‖x‖)) ^ (d - 2) * ((1 - ‖x‖) ^ (d - 1))⁻¹
        = c ^ (d - 2) := by
      rw [mul_pow, show d - 1 = (d - 2) + 1 by omega, pow_succ]
      field_simp
    rw [heq, Real.norm_of_nonneg (pow_nonneg hc.le _),
      Real.norm_of_nonneg (zero_le_one.trans h2)]
    exact le_mul_of_one_le_right (pow_nonneg hc.le _) h2

/-- With the intensity `(1 - |x|)^(1-d)` the expected number of obstacles is infinite. -/
private lemma intensity_inv_pow_ball_eq_top (hd : 2 ≤ d) :
    intensity (ball 0 1) (fun x : Space d ↦ ((1 - ‖x‖) ^ (d - 1))⁻¹) (ball 0 1) = ∞ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set σ := (volume : Measure (Space d)).toSphere
  have hσ : σ univ ≠ 0 := by
    simp [σ, (measure_ball_pos volume (0 : Space d) one_pos).ne', show d ≠ 0 by omega]
  rw [intensity, withDensity_apply _ measurableSet_ball, Measure.restrict_restrict
    measurableSet_ball, inter_self, lintegral_ball_eq_polar (by omega) (by fun_prop)]
  by_contra hfin
  set K : ℝ≥0∞ := ENNReal.ofReal ((1 / 2) ^ (d - 1)) * σ univ with hK
  have hK0 : K ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hσ
  have hKtop : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hinv : ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - t)⁻¹) ≠ ∞ := by
    have hle : K * ∫⁻ t in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - t)⁻¹) ≤
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (d - 1)) *
          ∫⁻ ξ : sphere (0 : Space d) 1,
            ENNReal.ofReal (((1 - ‖t • (ξ : Space d)‖) ^ (d - 1))⁻¹) ∂σ := by
      rw [← lintegral_const_mul' _ _ hKtop]
      refine le_trans (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_)
        (lintegral_mono_set (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2)))
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have hn (ξ : sphere (0 : Space d) 1) : ‖t • (ξ : Space d)‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_of_mem_sphere, mul_one]
      simp only [hn, lintegral_const]
      rw [hK, mul_right_comm, ← mul_assoc]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_mul (by positivity)]
      have h2 : (1 - t) ^ (d - 1) ≤ 1 - t := by
        refine pow_le_of_le_one h1.le (by linarith) (by omega)
      refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_mul (by positivity))
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) ht.1.le _)
        (inv_anti₀ (pow_pos h1 _) h2) (inv_nonneg.2 h1.le) (by positivity)
    intro h0
    rw [h0, ENNReal.mul_top hK0, top_le_iff] at hle
    exact hfin hle
  have hint : IntegrableOn (fun t : ℝ ↦ (t - 1)⁻¹) (Ioo (1 / 2) 1) := by
    refine ⟨(by fun_prop : Measurable fun t : ℝ ↦ (t - 1)⁻¹).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_) hinv.lt_top
    rw [norm_inv, Real.norm_of_nonpos (by linarith [ht.2] : t - 1 ≤ 0), neg_sub]
  have := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).2 hint
  rw [intervalIntegrable_sub_inv_iff] at this
  rcases this with h1 | h1
  · norm_num at h1
  · exact h1 (right_mem_uIcc)

/-- **The remark on (12).** For `φ(t) = c (1 - t)` and `ν(t) = (1 - t)^(1-d)` there is percolation
diffusion, with probability `1`, although the expected number of obstacles is infinite; in fact
almost surely there are infinitely many obstacles. -/
theorem percolation_with_infinitely_many_obstacles (hd : 3 ≤ d) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) fun x ↦ ((1 - ‖x‖) ^ (d - 1))⁻¹)) :
    PercolationDiffusion P N (fun x ↦ c * (1 - ‖x‖)) ∧
      (∀ᵐ ω ∂P, Avoidable (archipelago (ball 0 1) (fun x ↦ c * (1 - ‖x‖)) (N ω))) ∧
      ∫⁻ ω, N ω (ball 0 1) ∂P = ∞ ∧ ∀ᵐ ω ∂P, N ω (ball 0 1) = ∞ := by
  have := hN.isProbabilityMeasure
  have h := admissible_inv_pow hd hc hc1
  have hperc : PercolationDiffusion P N (fun x : Space d ↦ c * (1 - ‖x‖)) := by
    refine (corollary1 (φ₀ := fun t ↦ c * (1 - t)) (ν₀ := fun t ↦ ((1 - t) ^ (d - 1))⁻¹)
      hd h hN).2 ?_
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (c ^ (d - 2))) ?_
      (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_)
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioo_lt_top.ne
    have h1 : 0 < 1 - t := by linarith [ht.2]
    refine (congrArg ENNReal.ofReal ?_).le
    rw [mul_pow, show d - 1 = (d - 2) + 1 by omega, pow_succ]
    field_simp
  have htop := intensity_inv_pow_ball_eq_top (show 2 ≤ d by omega)
  have hae : ∀ᵐ ω ∂P, N ω (ball 0 1) = ∞ := hN.2.2 _ measurableSet_ball htop
  exact ⟨hperc, (theorem1 hd h hN).2 hperc,
    (hN.lintegral_apply measurableSet_ball).trans htop, hae⟩

end PD
