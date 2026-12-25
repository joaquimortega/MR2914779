/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.LimitMeasure
public import AnalysisToolkit.Sphere.Euclidean.Surface

/-!
# The boundary density of a limit measure

The kernel integrals of the limit measure `Λ` near the sphere, by differentiation of `Λ` with
respect to the surface measure. Blueprint: `blueprint/M05_LemmaOne.md`, Part 2.

## Implementation notes

* The bounds for the surface measure of small balls are those of AnalysisToolkit.
* SIMPLIFICATION: in `tendsto_lintegral_kernel` the dyadic shells are not cut at a radius `r₀`
  depending on `ε`. The kernel is bounded by a whole dyadic series, and dominated convergence for
  series replaces the estimate with `ε`.
* In `exists_density` the Lebesgue points come from
  `VitaliFamily.ae_tendsto_average_norm_sub`, not from rational approximation. The kernel lemma is
  applied separately to the singular part and to `|θ' - θ τ| σ'`.
* The bound in `exists_density` is proved with lower Lebesgue integrals, so that no measurability
  of the quotient kernel is needed there.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {v : Space d → ℝ} {Λ : Measure (Space d)}

/-- The surface measure of the unit sphere, as a measure on `ℝᵈ`. -/
def surfaceMeasure (d : ℕ) : Measure (Space d) :=
  (volume : Measure (Space d)).toSphere.map Subtype.val

private instance : IsFiniteMeasure (surfaceMeasure d) := by
  unfold surfaceMeasure; infer_instance

private theorem measurableEmbedding_val :
    MeasurableEmbedding (Subtype.val : sphere (0 : Space d) 1 → Space d) :=
  MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet

private theorem surfaceMeasure_apply (s : Set (Space d)) :
    surfaceMeasure d s = (volume : Measure (Space d)).toSphere (Subtype.val ⁻¹' s) :=
  measurableEmbedding_val.map_apply _ s

/-- The surface measure of `closedBall τ r` is comparable with `r^(d-1)`. -/
theorem exists_surfaceMeasure_closedBall_bounds (hd : 3 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ τ ∈ sphere (0 : Space d) 1, ∀ r, 0 < r → r ≤ 2 →
      c * r ^ (d - 1) ≤ (surfaceMeasure d).real (closedBall τ r) ∧
        (surfaceMeasure d).real (closedBall τ r) ≤ C * r ^ (d - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  simp only [Nat.add_sub_cancel]
  obtain ⟨c, C, hc, h⟩ := AnalysisToolkit.exists_sphereMeasure_ball_bounds hn
  obtain ⟨K, hK⟩ := AnalysisToolkit.exists_sphereMeasure_ball_le hn
  refine ⟨c, K * 2 ^ n + 1, NNReal.coe_pos.2 hc, by positivity, fun τ hτ r hr hr2 ↦ ?_⟩
  have hpre : (Subtype.val ⁻¹' closedBall τ r : Set (sphere (0 : Space (n + 1)) 1)) =
      closedBall ⟨τ, hτ⟩ r := rfl
  rw [measureReal_def, surfaceMeasure_apply, hpre]
  constructor
  · have h1 := (h ⟨τ, hτ⟩ r hr hr2).1.trans (measure_mono ball_subset_closedBall)
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at h2
  · have h1 := (measure_mono (closedBall_subset_ball (by linarith : r < 2 * r))).trans
      (hK ⟨τ, hτ⟩ (2 * r) (by positivity))
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity),
      mul_pow, ← mul_assoc] at h2
    refine h2.trans ?_
    gcongr
    linarith

/-- The dyadic bound of the kernel: one term of the series already dominates it. -/
private theorem ofReal_kernel_le_tsum {s ρ : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ) (d : ℕ) :
    ENNReal.ofReal (s / (ρ + s) ^ d) ≤ ∑' j : ℕ,
      if ρ ≤ 2 ^ j * s then ENNReal.ofReal (2 ^ d * s / (2 ^ j * s) ^ d) else 0 := by
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, ρ ≤ 2 ^ j * s ∧ 2 ^ j * s ≤ 2 * (ρ + s) := by
    rcases le_or_gt ρ s with h | h
    · exact ⟨0, by simpa using h, by rw [pow_zero]; linarith⟩
    · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div₀ hs).2 h.le) one_lt_two
      rw [le_div_iff₀ hs] at hn1
      rw [div_lt_iff₀ hs] at hn2
      refine ⟨n + 1, hn2.le, ?_⟩
      rw [pow_succ]
      linarith
  refine le_trans ?_ (_root_.le_tsum _ j)
  rw [ite_eq_left hj1]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := pow_le_pow_left₀ (by positivity) hj2 d
  rw [mul_pow 2 (ρ + s)] at h
  calc s * (2 ^ j * s) ^ d ≤ s * (2 ^ d * (ρ + s) ^ d) := by gcongr
    _ = 2 ^ d * s * (ρ + s) ^ d := by ring

/-- The kernel lemma: if the mass of the finite measure `m` in the balls around `τ` is
`o(r^(d-1))`, then `∫ s / (|y - τ| + s)^d dm(y) → 0` as `s → 0⁺`. -/
theorem tendsto_lintegral_kernel (hd : 3 ≤ d) {m : Measure (Space d)} [IsFiniteMeasure m]
    {τ : Space d}
    (h : Tendsto (fun r : ℝ ↦ m.real (closedBall τ r) / r ^ (d - 1)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s : ℝ ↦ ∫⁻ y, ENNReal.ofReal (s / (dist y τ + s) ^ d) ∂m) (𝓝[>] 0) (𝓝 0) := by
  set M : ℝ → ℝ := fun r ↦ m.real (closedBall τ r) / r ^ (d - 1) with hM
  -- `M` is bounded on `(0, ∞)`
  obtain ⟨B, _, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ r, 0 < r → M r ≤ B := by
    have h1 := h.eventually_le_const one_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨r₀, hr₀, h1⟩ := h1
    refine ⟨max 1 (m.real univ / (r₀ / 2) ^ (d - 1)), by positivity, fun r hr ↦ ?_⟩
    rcases lt_or_ge r r₀ with hrr | hrr
    · exact (h1 (by rwa [Real.dist_0_eq_abs, abs_of_pos hr]) hr).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      exact div_le_div₀ measureReal_nonneg (measureReal_mono (subset_univ _)) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) _)
  -- the integral is bounded by a dyadic series
  have hbound : ∀ s : ℝ, 0 < s → ∫⁻ y, ENNReal.ofReal (s / (dist y τ + s) ^ d) ∂m ≤
      ENNReal.ofReal (∑' j : ℕ, 2 ^ d * ((1 / 2) ^ j * M (2 ^ j * s))) := by
    intro s hs
    have hterm : ∀ j : ℕ, 2 ^ d * s / (2 ^ j * s) ^ d * m.real (closedBall τ (2 ^ j * s)) =
        2 ^ d * ((1 / 2) ^ j * M (2 ^ j * s)) := by
      intro j
      have h2 : (2 ^ j * s) ^ d = (2 ^ j * s) ^ (d - 1) * (2 ^ j * s) := by
        rw [← pow_succ]; congr 1; omega
      simp only [hM, h2, one_div, inv_pow]
      field_simp
    have hMnn : ∀ j : ℕ, 0 ≤ M (2 ^ j * s) := fun j ↦
      div_nonneg measureReal_nonneg (by positivity)
    have hsum : Summable fun j : ℕ ↦ 2 ^ d * ((1 / 2) ^ j * M (2 ^ j * s)) :=
      (Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (by positivity) (hMnn j))
        (fun j ↦ mul_le_mul_of_nonneg_left (hB _ (by positivity)) (by positivity))
        (summable_geometric_two.mul_right B)).mul_left _
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity) (hMnn j))) hsum]
    have hmeas : ∀ j : ℕ, Measurable ((closedBall τ (2 ^ j * s)).indicator
        fun _ : Space d ↦ ENNReal.ofReal (2 ^ d * s / (2 ^ j * s) ^ d)) :=
      fun j ↦ measurable_const.indicator measurableSet_closedBall
    calc ∫⁻ y, ENNReal.ofReal (s / (dist y τ + s) ^ d) ∂m
        ≤ ∫⁻ y, ∑' j : ℕ, (closedBall τ (2 ^ j * s)).indicator
            (fun _ ↦ ENNReal.ofReal (2 ^ d * s / (2 ^ j * s) ^ d)) y ∂m := by
          refine lintegral_mono fun y ↦ ?_
          exact ofReal_kernel_le_tsum hs dist_nonneg d
      _ = ∑' j : ℕ, ENNReal.ofReal (2 ^ d * ((1 / 2) ^ j * M (2 ^ j * s))) := by
          rw [lintegral_tsum fun j ↦ (hmeas j).aemeasurable]
          refine tsum_congr fun j ↦ ?_
          rw [lintegral_indicator_const measurableSet_closedBall, ← hterm j,
            ENNReal.ofReal_mul (by positivity), ofReal_measureReal]
  -- the series tends to zero by dominated convergence
  have hlim : Tendsto (fun s : ℝ ↦ ∑' j : ℕ, 2 ^ d * ((1 / 2) ^ j * M (2 ^ j * s)))
      (𝓝[>] 0) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun j : ℕ ↦ 2 ^ d * ((1 / 2) ^ j * B))
      ((summable_geometric_two.mul_right B).mul_left _) (fun j ↦ ?_) ?_
    · have h2 : Tendsto (fun s : ℝ ↦ 2 ^ j * s) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          exact mem_Ioi.2 (by positivity)
      simpa using ((h.comp h2).const_mul ((1 / 2 : ℝ) ^ j)).const_mul ((2 : ℝ) ^ d)
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) j
      have h0 : 0 ≤ M (2 ^ j * s) := div_nonneg measureReal_nonneg (by positivity)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) h0))]
      gcongr
      exact hB _ (by positivity)
  rw [tsum_zero] at hlim
  have hlim' := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hbound s hs

private theorem ae_toSphere_of_ae_surfaceMeasure {p : Space d → Prop}
    (h : ∀ᵐ y ∂surfaceMeasure d, p y) :
    ∀ᵐ τ : sphere (0 : Space d) 1 ∂volume.toSphere, p τ :=
  ae_of_ae_map measurableEmbedding_val.measurable.aemeasurable h

private theorem ae_norm_eq_one_surfaceMeasure :
    ∀ᵐ y ∂surfaceMeasure d, ‖y‖ = 1 := by
  refine (measurableEmbedding_val.ae_map_iff).2 (ae_of_all _ fun τ ↦ ?_)
  exact mem_sphere_zero_iff_norm.1 τ.property

private theorem integral_poisson_surfaceMeasure (hd : 3 ≤ d) {x : Space d} (hx : ‖x‖ < 1) :
    ∫ y, ballPoissonKernel d x y ∂surfaceMeasure d = 1 := by
  rw [surfaceMeasure, measurableEmbedding_val.integral_map]
  exact integral_ballPoissonKernel (by omega) hx

private theorem lintegral_poisson_surfaceMeasure (hd : 3 ≤ d) {x : Space d} (hx : ‖x‖ < 1) :
    ∫⁻ y, ENNReal.ofReal (ballPoissonKernel d x y) ∂surfaceMeasure d = 1 := by
  have h1 := integral_poisson_surfaceMeasure hd hx
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero (by simp [h1])), h1,
    ENNReal.ofReal_one]
  filter_upwards [ae_norm_eq_one_surfaceMeasure] with y hy
  refine (ballPoissonKernel_pos hx fun h ↦ ?_).le
  rw [h, hy] at hx
  exact lt_irrefl _ hx

/-- The measures that give little mass to small balls, compared with the surface measure. -/
private theorem tendsto_measureReal_div_pow (hd : 3 ≤ d) {m : Measure (Space d)} {τ : Space d}
    (hτ : τ ∈ sphere (0 : Space d) 1)
    (h : Tendsto (fun r : ℝ ↦ m.real (closedBall τ r) / (surfaceMeasure d).real (closedBall τ r))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ m.real (closedBall τ r) / r ^ (d - 1)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, C, hc, -, hb⟩ := exists_surfaceMeasure_closedBall_bounds hd
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ 2 :=
    (eventually_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds two_pos))
  refine squeeze_zero' ?_ ?_ (by simpa using h.mul_const C)
  · filter_upwards [hev] with r hr
    exact div_nonneg measureReal_nonneg (pow_nonneg hr.1.le _)
  · filter_upwards [hev] with r hr
    obtain ⟨h1, h2⟩ := hb τ hτ r hr.1 hr.2
    have hp : 0 < r ^ (d - 1) := pow_pos hr.1 _
    have hS : 0 < (surfaceMeasure d).real (closedBall τ r) := (mul_pos hc hp).trans_le h1
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hp hS, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 measureReal_nonneg

/-- Differentiation of `Λ` with respect to the surface measure. -/
private theorem ae_tendsto_differentiation (hd : 3 ≤ d) (Λ : Measure (Space d))
    [IsFiniteMeasure Λ] :
    ∀ᵐ τ : sphere (0 : Space d) 1 ∂volume.toSphere,
      Tendsto (fun r : ℝ ↦ (Λ.singularPart (surfaceMeasure d)).real (closedBall (τ : Space d) r) /
          r ^ (d - 1)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ ((surfaceMeasure d).withDensity fun y ↦
          ENNReal.ofReal |(Λ.rnDeriv (surfaceMeasure d) y).toReal -
            (Λ.rnDeriv (surfaceMeasure d) τ).toReal|).real (closedBall (τ : Space d) r) /
          r ^ (d - 1)) (𝓝[>] 0) (𝓝 0) := by
  set σ := surfaceMeasure d with hσ
  set f : Space d → ℝ := fun y ↦ (Λ.rnDeriv σ y).toReal
  have hfint : Integrable f σ := Measure.integrable_toReal_rnDeriv
  have h1 := Besicovitch.ae_tendsto_rnDeriv (Λ.singularPart σ) σ
  have h2 := (Besicovitch.vitaliFamily σ).ae_tendsto_average_norm_sub hfint.locallyIntegrable
  have h3 := Measure.rnDeriv_singularPart Λ σ
  have h : ∀ᵐ y ∂σ,
      Tendsto (fun r : ℝ ↦ Λ.singularPart σ (closedBall y r) / σ (closedBall y r))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ ⨍ z in closedBall y r, ‖f z - f y‖ ∂σ) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    refine ⟨?_, hy2.comp (Besicovitch.tendsto_filterAt σ y)⟩
    rwa [hy3] at hy1
  filter_upwards [ae_toSphere_of_ae_surfaceMeasure h] with τ hτ
  refine ⟨?_, ?_⟩
  · refine tendsto_measureReal_div_pow hd τ.property ?_
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hτ.1
    simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_zero, ← measureReal_def]
      using this
  · refine tendsto_measureReal_div_pow hd τ.property ?_
    refine hτ.2.congr fun r ↦ ?_
    have hint : Integrable (fun z ↦ |f z - f τ|) (σ.restrict (closedBall (τ : Space d) r)) :=
      (hfint.sub (integrable_const _)).abs.restrict
    have h4 : (σ.withDensity fun y ↦ ENNReal.ofReal |f y - f τ|).real (closedBall (τ : Space d) r)
        = ∫ z in closedBall (τ : Space d) r, |f z - f τ| ∂σ := by
      rw [measureReal_def, withDensity_apply _ measurableSet_closedBall,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
          hint.aestronglyMeasurable]
    rw [h4, setAverage_eq, smul_eq_mul, inv_mul_eq_div]
    simp only [Real.norm_eq_abs, ← hσ]

private theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) : ENNReal.ofReal (∫ a, g a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂μ := by
  by_cases hg : Integrable g μ
  · calc _ ≤ ENNReal.ofReal (∫ a, max (g a) 0 ∂μ) :=
          ENNReal.ofReal_le_ofReal (integral_mono hg hg.pos_part fun a ↦ le_max_left _ _)
      _ = ∫⁻ a, ENNReal.ofReal (max (g a) 0) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hg.pos_part (ae_of_all _ fun a ↦ le_max_right _ _)
      _ = _ := by simp
  · simp [integral_undef hg]

/-- Away from the pole and in a cone at `τ`, the quotient kernel is bounded by the kernel of
`tendsto_lintegral_kernel`. -/
private theorem exists_mul_quotientKernel_le (hd : 3 ≤ d) (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ y : Space d, ‖x‖ < 1 → dist x τ ≤ α * (1 - ‖x‖) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (dist x y < β * (1 - ‖x‖) → t = 0) →
        0 ≤ t * quotientKernel d x y ∧
          t * quotientKernel d x y ≤ C * ((1 - ‖x‖) / (dist y τ + (1 - ‖x‖)) ^ d) := by
  obtain ⟨C, hC, hK⟩ := exists_quotientKernel_le hd
  set κ : ℝ := 1 + (|α| + 1) / β with hκ
  have : 0 < κ := by positivity
  refine ⟨C * κ ^ d, by positivity, fun x τ y hx hxτ t ht0 ht1 ht ↦ ?_⟩
  set s : ℝ := 1 - ‖x‖ with hs
  have hs0 : 0 < s := by linarith
  have hrhs : 0 ≤ C * κ ^ d * (s / (dist y τ + s) ^ d) := by
    have : 0 ≤ dist y τ := dist_nonneg
    positivity
  rcases lt_or_ge (dist x y) (β * s) with hfar | hfar
  · rw [ht hfar, zero_mul]
    exact ⟨le_rfl, hrhs⟩
  have hxy : 0 < dist x y := (mul_pos hβ hs0).trans_le hfar
  have hxy' : x ≠ y := dist_pos.1 hxy
  have hK0 := quotientKernel_nonneg hd hx hxy'
  refine ⟨mul_nonneg ht0 hK0, (mul_le_of_le_one_left hK0 ht1).trans ?_⟩
  refine (hK x y hx hxy').trans ?_
  rw [← hs, ← dist_eq_norm]
  have h1 : dist y τ + s ≤ κ * dist x y := by
    have h2 : dist y τ ≤ dist x y + dist x τ := dist_triangle_left y τ x
    have h3 : dist x τ ≤ |α| * s := hxτ.trans (by gcongr; exact le_abs_self α)
    have h4 : (|α| + 1) * s ≤ (|α| + 1) / β * dist x y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hβ, mul_assoc, mul_comm s]
      gcongr
    rw [hκ, add_mul, one_mul]
    linarith
  have hden : 0 < dist y τ + s := add_pos_of_nonneg_of_pos dist_nonneg hs0
  have h5 : s / dist x y ^ d ≤ κ ^ d * (s / (dist y τ + s) ^ d) := by
    rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hxy _) (pow_pos hden _)]
    calc s * (dist y τ + s) ^ d ≤ s * (κ * dist x y) ^ d := by gcongr
      _ = κ ^ d * s * dist x y ^ d := by rw [mul_pow]; ring
  calc C * (s / dist x y ^ d) ≤ C * (κ ^ d * (s / (dist y τ + s) ^ d)) := by gcongr
    _ = _ := by ring

/-- The boundary density of `Λ`: there are `θ ≥ 0` on the sphere with `θ σ ≤ Λ`, such that for
almost every `τ` the kernel integrals away from the pole have upper limit at most `θ τ` as the pole
tends to `τ` in a cone. The aperture of the cone is `α`, and "away from the pole" is
`β (1 - |x|) ≤ |x - y|`. -/
theorem IsLimitMeasure.exists_density (hd : 3 ≤ d) (hΛ : IsLimitMeasure v Λ) :
    ∃ θ : sphere (0 : Space d) 1 → ℝ≥0, Measurable θ ∧
      (∀ T : Set (sphere (0 : Space d) 1), MeasurableSet T →
        ∫⁻ τ in T, θ τ ∂volume.toSphere ≤ Λ (Subtype.val '' T)) ∧
      ∀ᵐ τ : sphere (0 : Space d) 1 ∂volume.toSphere, ∀ α β ε : ℝ, 0 < β → 0 < ε →
        ∃ η > (0 : ℝ), ∀ x ∈ ball (0 : Space d) 1, 1 - ‖x‖ < η →
          dist x τ ≤ α * (1 - ‖x‖) → ∀ ψ : Space d → ℝ, Continuous ψ → (∀ y, 0 ≤ ψ y) →
          (∀ y, ψ y ≤ 1) → (∀ y, dist x y < β * (1 - ‖x‖) → ψ y = 0) →
            ∫ y, ψ y * quotientKernel d x y ∂Λ ≤ θ τ + ε := by
  have := hΛ.isFiniteMeasure
  set σ := surfaceMeasure d with hσ
  set θ' := Λ.rnDeriv σ with hθ'
  have hθ'm : Measurable θ' := Measure.measurable_rnDeriv _ _
  refine ⟨fun τ ↦ (θ' τ).toNNReal,
    (hθ'm.comp measurable_subtypeVal).ennreal_toNNReal, fun T _ ↦ ?_, ?_⟩
  · calc ∫⁻ τ in T, ((θ' τ).toNNReal : ℝ≥0∞) ∂volume.toSphere
        ≤ ∫⁻ τ in T, θ' τ ∂volume.toSphere :=
          lintegral_mono fun _ ↦ ENNReal.coe_toNNReal_le_self
      _ = ∫⁻ y in Subtype.val '' T, θ' y ∂σ := by
          rw [hσ, surfaceMeasure, measurableEmbedding_val.restrict_map,
            measurableEmbedding_val.lintegral_map,
            preimage_image_eq _ Subtype.val_injective]
      _ ≤ Λ (Subtype.val '' T) := Measure.setLIntegral_rnDeriv_le _
  filter_upwards [ae_tendsto_differentiation hd Λ] with τ hτ α β ε hβ hε
  set f : Space d → ℝ := fun y ↦ (θ' y).toReal with hf
  have hfm : Measurable f := hθ'm.ennreal_toReal
  set g : Space d → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |f y - f τ|
  have hgm : Measurable g := (hfm.sub_const _).abs.ennreal_ofReal
  have : IsFiniteMeasure (σ.withDensity g) :=
    isFiniteMeasure_withDensity_ofReal
      (Measure.integrable_toReal_rnDeriv.sub (integrable_const (f τ))).abs.2
  obtain ⟨C, hC, hK⟩ := exists_mul_quotientKernel_le hd α hβ
  set k : ℝ → Space d → ℝ≥0∞ := fun s y ↦ ENNReal.ofReal (s / (dist y τ + s) ^ d) with hk
  have hkm : ∀ s, Measurable (k s) := fun s ↦ by fun_prop
  have htend : Tendsto (fun s ↦ ENNReal.ofReal C *
      (∫⁻ y, k s y ∂Λ.singularPart σ + ∫⁻ y, k s y ∂σ.withDensity g)) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul
      ((tendsto_lintegral_kernel hd hτ.1).add (tendsto_lintegral_kernel hd hτ.2))
      (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    simpa using this
  have hev := htend.eventually_le_const (ENNReal.ofReal_pos.2 hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη, hev⟩ := hev
  refine ⟨η, hη, fun x hx hxη hxτ ψ _ hψ0 hψ1 hψ ↦ ?_⟩
  rw [mem_ball_zero_iff] at hx
  set s : ℝ := 1 - ‖x‖
  have hs0 : 0 < s := by linarith
  have hsmall := hev (by rwa [Real.dist_0_eq_abs, abs_of_pos hs0]) (mem_Ioi.2 hs0)
  set G : Space d → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ψ y * quotientKernel d x y) with hG
  have hGk : ∀ y, G y ≤ ENNReal.ofReal C * k s y := fun y ↦ by
    rw [hk, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (hK x τ y hx hxτ (ψ y) (hψ0 y) (hψ1 y) (hψ y)).2
  -- the singular part
  have hsing : ∫⁻ y, G y ∂Λ.singularPart σ ≤
      ENNReal.ofReal C * ∫⁻ y, k s y ∂Λ.singularPart σ := by
    rw [← lintegral_const_mul _ (hkm s)]
    exact lintegral_mono hGk
  -- the absolutely continuous part
  set P : Space d → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ballPoissonKernel d x y) with hP
  have hPm : Measurable P := by
    refine Measurable.ennreal_ofReal ?_
    rw [show ballPoissonKernel d x = _ from funext (ballPoissonKernel_def x)]
    fun_prop
  have hac : ∫⁻ y, G y ∂σ.withDensity θ' ≤
      ENNReal.ofReal (f τ) + ENNReal.ofReal C * ∫⁻ y, k s y ∂σ.withDensity g := by
    have hpt : ∀ᵐ y ∂σ, (θ' * G) y ≤
        ENNReal.ofReal (f τ) * P y + ENNReal.ofReal C * (g * k s) y := by
      filter_upwards [Measure.rnDeriv_lt_top Λ σ, ae_norm_eq_one_surfaceMeasure] with y hy hy1
      have h1 : θ' y ≤ ENNReal.ofReal (f τ) + g y := by
        have hy' : θ' y ≠ ∞ := hy.ne
        conv_lhs => rw [← ENNReal.ofReal_toReal hy']
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
        have := le_abs_self (f y - f τ)
        simp only [hf] at this ⊢
        linarith
      have h2 : G y ≤ P y := by
        simp only [hG, hP, quotientKernel, hy1, lt_irrefl, ite_false]
        refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left ?_ (hψ1 y))
        refine (ballPoissonKernel_pos hx fun h ↦ ?_).le
        rw [h, hy1] at hx
        exact lt_irrefl _ hx
      calc θ' y * G y ≤ (ENNReal.ofReal (f τ) + g y) * G y := by gcongr
        _ = ENNReal.ofReal (f τ) * G y + g y * G y := add_mul _ _ _
        _ ≤ ENNReal.ofReal (f τ) * P y + g y * (ENNReal.ofReal C * k s y) := by
            gcongr
            exact hGk y
        _ = _ := by rw [Pi.mul_apply, mul_left_comm]
    calc ∫⁻ y, G y ∂σ.withDensity θ' ≤ ∫⁻ y, (θ' * G) y ∂σ :=
          lintegral_withDensity_le_lintegral_mul _ hθ'm _
      _ ≤ ∫⁻ y, ENNReal.ofReal (f τ) * P y + ENNReal.ofReal C * (g * k s) y ∂σ :=
          lintegral_mono_ae hpt
      _ = _ := by
          rw [lintegral_add_left (hPm.const_mul _), lintegral_const_mul _ hPm,
            lintegral_const_mul _ (hgm.mul (hkm s)),
            lintegral_withDensity_eq_lintegral_mul _ hgm (hkm s), hP,
            lintegral_poisson_surfaceMeasure hd hx, mul_one]
  have htot : ∫⁻ y, G y ∂Λ ≤ ENNReal.ofReal (f τ) + ENNReal.ofReal ε := by
    calc ∫⁻ y, G y ∂Λ = ∫⁻ y, G y ∂Λ.singularPart σ + ∫⁻ y, G y ∂σ.withDensity θ' := by
          have : SigmaFinite σ := by rw [hσ]; infer_instance
          rw [← lintegral_add_measure, hθ', ← Measure.haveLebesgueDecomposition_add Λ σ]
      _ ≤ ENNReal.ofReal C * ∫⁻ y, k s y ∂Λ.singularPart σ +
          (ENNReal.ofReal (f τ) + ENNReal.ofReal C * ∫⁻ y, k s y ∂σ.withDensity g) :=
          add_le_add hsing hac
      _ = ENNReal.ofReal (f τ) + ENNReal.ofReal C *
          (∫⁻ y, k s y ∂Λ.singularPart σ + ∫⁻ y, k s y ∂σ.withDensity g) := by ring
      _ ≤ _ := by gcongr
  have hfin := (ofReal_integral_le_lintegral _).trans htot
  have hf0 : 0 ≤ f τ := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_add hf0 hε.le, ENNReal.ofReal_le_ofReal_iff (add_nonneg hf0 hε.le)] at hfin
  exact hfin

/-- If `v` is less than `1` somewhere, its boundary density is less than `1` on a set of positive
measure. -/
theorem IsLimitMeasure.measure_density_lt_one_ne_zero (hd : 3 ≤ d) (hΛ : IsLimitMeasure v Λ)
    {θ : sphere (0 : Space d) 1 → ℝ≥0}
    (hθ : ∀ T : Set (sphere (0 : Space d) 1), MeasurableSet T →
      ∫⁻ τ in T, θ τ ∂volume.toSphere ≤ Λ (Subtype.val '' T))
    (hlt : ∃ x ∈ ball (0 : Space d) 1, v x < 1) :
    (volume : Measure (Space d)).toSphere {τ | θ τ < 1} ≠ 0 := by
  intro h0
  have := hΛ.isFiniteMeasure
  have h1 : ∀ᵐ τ : sphere (0 : Space d) 1 ∂volume.toSphere, (1 : ℝ≥0∞) ≤ θ τ := by
    rw [ae_iff]
    simpa only [ENNReal.one_le_coe_iff, not_le] using h0
  have hle : surfaceMeasure d ≤ Λ := by
    refine Measure.le_iff.2 fun S hS ↦ ?_
    set T : Set (sphere (0 : Space d) 1) := Subtype.val ⁻¹' S
    calc surfaceMeasure d S = ∫⁻ _ in T, 1 ∂volume.toSphere := by
          rw [setLIntegral_one, surfaceMeasure_apply]
      _ ≤ ∫⁻ τ in T, θ τ ∂volume.toSphere := lintegral_mono_ae (ae_restrict_of_ae h1)
      _ ≤ Λ (Subtype.val '' T) := hθ T (measurable_subtypeVal hS)
      _ ≤ Λ S := measure_mono (image_preimage_subset _ _)
  obtain ⟨x, hx, hvx⟩ := hlt
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  set δ : ℝ := 1 - ‖x‖ with hδ
  have hδ0 : 0 < δ := by linarith
  set ψ : Space d → ℝ := fun y ↦ max 0 (min 1 (2 * dist x y / δ - 1)) with hψ
  have hψc : Continuous ψ := by fun_prop
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦ le_max_left _ _
  have hψ1 : ∀ y, ψ y ≤ 1 := fun y ↦ max_le zero_le_one (min_le_left _ _)
  have hψn : ∀ y, dist x y < δ / 2 → ψ y = 0 := by
    intro y hy
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rw [sub_nonpos, div_le_one hδ0]
    linarith
  have hψx : ∀ᶠ y in 𝓝 x, ψ y = 0 := by
    filter_upwards [ball_mem_nhds x (half_pos hδ0)] with y hy
    exact hψn y (by rwa [dist_comm])
  have hint := hΛ.integral_le x hx ψ hψc hψ0 hψ1 hψx
  set g : Space d → ℝ := fun y ↦ ψ y * quotientKernel d x y with hg
  have hg0 : ∀ y, 0 ≤ g y := by
    intro y
    rcases eq_or_ne x y with rfl | hxy
    · simp [hg, hψn x (by simpa using half_pos hδ0)]
    · exact mul_nonneg (hψ0 y) (quotientKernel_nonneg hd hx1 hxy)
  have hgc : ContinuousOn g (closedBall 0 1) := by
    intro y hy
    rcases eq_or_ne x y with rfl | hxy
    · have : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hψx] with z hz
        simp [hg, hz]
      exact (continuousAt_const.congr this.symm).continuousWithinAt
    refine hψc.continuousWithinAt.mul ?_
    have hmem : ∀ z ∈ closedBall (0 : Space d) 1 ∩ {x}ᶜ,
        (x, z) ∈ {p : Space d × Space d | ‖p.1‖ < 1 ∧ ‖p.2‖ ≤ 1 ∧ p.1 ≠ p.2} :=
      fun z hz ↦ ⟨hx1, mem_closedBall_zero_iff.1 hz.1, Ne.symm hz.2⟩
    have h2 := (continuousOn_quotientKernel hd).comp
      (Continuous.prodMk_right x).continuousOn hmem
    exact (continuousWithinAt_inter (isOpen_compl_singleton.mem_nhds hxy.symm)).1
      (h2 y ⟨hy, hxy.symm⟩)
  have hgi : Integrable g Λ := by
    have h2 : Λ.restrict (closedBall 0 1) = Λ :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hΛ.compl_closedBall)
    rw [← h2]
    exact hgc.integrableOn_compact (isCompact_closedBall _ _)
  have hσ : ∫ y, g y ∂surfaceMeasure d = 1 := by
    rw [← integral_poisson_surfaceMeasure hd hx1]
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_eq_one_surfaceMeasure] with y hy
    have h2 : δ ≤ dist x y := by
      rw [hδ, dist_comm, dist_eq_norm, ← hy]
      exact norm_sub_norm_le y x
    have h3 : ψ y = 1 := by
      have h4 : 1 ≤ 2 * dist x y / δ - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ hδ0]
        linarith
      simp only [hψ, min_eq_left h4, max_eq_right zero_le_one]
    simp only [hg, h3, one_mul, quotientKernel, hy, lt_irrefl, ite_false]
  have := integral_mono_measure hle (ae_of_all _ hg0) hgi
  linarith

end PD
