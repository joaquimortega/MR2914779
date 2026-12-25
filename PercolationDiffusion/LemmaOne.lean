/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.BoundaryDensity
public import PercolationDiffusion.GreenApprox
public import PercolationDiffusion.LemmaOneIf
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Lemma 1: avoidable sets and the Wiener-type series

A relatively closed set `A` in the unit ball is avoidable if and only if `W(A, τ) < ∞` for the
points `τ` of a set of positive measure of the sphere (`lemma1`, Lemma 1 of the paper). The
sufficiency is `avoidable_of_wienerSeries_lt_top`. For the necessity a superharmonic function that
shows avoidability is approximated by Green potentials; the limit of their densities is a measure on
the closed ball whose boundary density is less than `1` on a set of positive measure, and the series
is integrable on a part of this set. Blueprint: `blueprint/M05_LemmaOne.md`, Part 3.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {A : Set (Space d)} {a : ℕ → Space d} {ℓ : ℕ → ℝ}

/-- The cut-off of a cube: `1` at distance at most `ℓ / 8`, and `0` at distance at least `ℓ / 4`. -/
def cubeCutoff (a : Space d) (ℓ : ℝ) (y : Space d) : ℝ :=
  max 0 (min 1 (2 - 8 * infDist y (cube a ℓ) / ℓ))

/-- The cut-off of a cube is continuous. -/
lemma continuous_cubeCutoff (a : Space d) (ℓ : ℝ) : Continuous (cubeCutoff a ℓ) := by
  have := continuous_infDist_pt (cube a ℓ)
  unfold cubeCutoff
  fun_prop

/-- The cut-off of a cube is nonnegative. -/
lemma cubeCutoff_nonneg (a : Space d) (ℓ : ℝ) (y : Space d) : 0 ≤ cubeCutoff a ℓ y :=
  le_max_left _ _

/-- The cut-off of a cube is at most `1`. -/
lemma cubeCutoff_le_one (a : Space d) (ℓ : ℝ) (y : Space d) : cubeCutoff a ℓ y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- The cut-off of a cube is `1` at distance at most `ℓ / 8` from the cube. -/
lemma cubeCutoff_eq_one {a y : Space d} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : infDist y (cube a ℓ) ≤ ℓ / 8) : cubeCutoff a ℓ y = 1 := by
  have h1 : 8 * infDist y (cube a ℓ) / ℓ ≤ 1 := by
    rw [div_le_one hℓ]
    linarith
  unfold cubeCutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The cut-off of a cube vanishes outside the fat cube. -/
lemma mem_fatCube_of_cubeCutoff_ne_zero {a y : Space d} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : cubeCutoff a ℓ y ≠ 0) : y ∈ fatCube a ℓ := by
  have hne : (cube a ℓ).Nonempty := ⟨a, corner_mem_cube a hℓ.le⟩
  have h1 : infDist y (cube a ℓ) ≤ ℓ / 4 := by
    by_contra hc
    refine h (max_eq_left ((min_le_right _ _).trans ?_))
    have : 2 ≤ 8 * infDist y (cube a ℓ) / ℓ := by
      rw [le_div_iff₀ hℓ]
      linarith [not_le.1 hc]
    linarith
  rw [fatCube, mem_cthickening_iff, ← ENNReal.ofReal_toReal (infEDist_ne_top hne)]
  exact ENNReal.ofReal_le_ofReal h1

private lemma tsupport_cubeCutoff_subset {a : Space d} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    tsupport (cubeCutoff a ℓ) ⊆ fatCube a ℓ :=
  closure_minimal (fun _ h ↦ mem_fatCube_of_cubeCutoff_ne_zero hℓ h) isClosed_cthickening

/-- The points of the sphere at distance at most `t` from a cube form a set of measure at most
`C t^(d-1)`. -/
private lemma exists_toSphere_infDist_le (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ → ∀ (k : ℕ) (t : ℝ), 0 < t →
      (volume : Measure (Space d)).toSphere
          {τ | infDist (τ : Space d) (cube (a k) (ℓ k)) ≤ t} ≤
        C * ENNReal.ofReal (t ^ (d - 1)) := by
  obtain ⟨_, C, _, hC, h⟩ := exists_surfaceMeasure_closedBall_bounds hd
  set σ := (volume : Measure (Space d)).toSphere
  set M : ℝ := max C (σ.real univ) * 3 ^ (d - 1) with hM
  have hM0 : 0 ≤ M := mul_nonneg (le_max_of_le_left hC.le) (by positivity)
  refine ⟨M.toNNReal, fun a ℓ hW k t ht ↦ ?_⟩
  set S := {τ : sphere (0 : Space d) 1 | infDist (τ : Space d) (cube (a k) (ℓ k)) ≤ t}
  rcases S.eq_empty_or_nonempty with h0 | ⟨τ', hτ'⟩
  · simp [h0]
  have hne : (cube (a k) (ℓ k)).Nonempty := ⟨_, corner_mem_cube (a k) (hW.pos k).le⟩
  have hsub : S ⊆ Subtype.val ⁻¹' closedBall (τ' : Space d) (3 * t) := by
    intro τ hτ
    obtain ⟨z, hz, hzd⟩ := (isCompact_cube (a k) (ℓ k)).exists_infDist_eq_dist hne (τ : Space d)
    obtain ⟨w, hw, hwd⟩ := (isCompact_cube (a k) (ℓ k)).exists_infDist_eq_dist hne (τ' : Space d)
    have h1 : dist (τ : Space d) z ≤ t := hzd ▸ hτ
    have h2 : dist (τ' : Space d) w ≤ t := hwd ▸ hτ'
    have h3 := dist_le_of_mem_cube hz hw
    have h4 := (hW.le_infDist k τ).trans hτ
    have h5 := dist_triangle4 (τ : Space d) z w τ'
    rw [dist_comm w] at h5
    simp only [mem_preimage, mem_closedBall]
    linarith
  have hfin : σ S ≠ ∞ := measure_ne_top _ _
  have key : σ.real S ≤ M * t ^ (d - 1) := by
    have hpow : M * t ^ (d - 1) = max C (σ.real univ) * (3 * t) ^ (d - 1) := by
      rw [hM, mul_pow, mul_assoc]
    rw [hpow]
    by_cases h3 : 3 * t ≤ 2
    · have h6 := (h τ' τ'.property (3 * t) (by positivity) h3).2
      rw [surfaceMeasure, map_measureReal_apply measurable_subtypeVal
        measurableSet_closedBall] at h6
      calc σ.real S ≤ σ.real (Subtype.val ⁻¹' closedBall (τ' : Space d) (3 * t)) :=
            measureReal_mono hsub
        _ ≤ C * (3 * t) ^ (d - 1) := h6
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · calc σ.real S ≤ σ.real univ := measureReal_mono (subset_univ _)
        _ ≤ max C (σ.real univ) * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ _ := by
          gcongr
          exact one_le_pow₀ (by linarith)
  calc σ S = ENNReal.ofReal (σ.real S) := (ofReal_measureReal hfin).symm
    _ ≤ ENNReal.ofReal (M * t ^ (d - 1)) := ENNReal.ofReal_le_ofReal key
    _ = M.toNNReal * ENNReal.ofReal (t ^ (d - 1)) := by
      rw [ENNReal.ofReal_mul hM0]
      rfl

/-- The integral over a subset `T` of the sphere of `ρₖ(τ)^(-d)` is at most
`C / dist(T, Qₖ)`. -/
theorem exists_lintegral_infDist_pow_le (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ (T : Set (sphere (0 : Space d) 1)) (k : ℕ) (s : ℝ), 0 < s →
        (∀ τ ∈ T, s ≤ infDist (τ : Space d) (cube (a k) (ℓ k))) →
        ∫⁻ τ in T, ENNReal.ofReal ((infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d)⁻¹)
          ∂volume.toSphere ≤ C * ENNReal.ofReal s⁻¹ := by
  obtain ⟨C, hC⟩ := exists_toSphere_infDist_le hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hC
  refine ⟨C * 2 ^ (n + 1), fun a ℓ hW T k s hs hT ↦ ?_⟩
  set σ := (volume : Measure (Space (n + 1))).toSphere
  set ρ : sphere (0 : Space (n + 1)) 1 → ℝ :=
    fun τ ↦ infDist (τ : Space (n + 1)) (cube (a k) (ℓ k))
  have hρm : Measurable ρ := measurable_infDist_sphere _
  set B : ℕ → Set (sphere (0 : Space (n + 1)) 1) :=
    fun j ↦ {τ | 2 ^ j * s ≤ ρ τ ∧ ρ τ ≤ 2 ^ (j + 1) * s}
  have hBm : ∀ j, MeasurableSet (B j) := fun j ↦
    (measurableSet_le measurable_const hρm).inter (measurableSet_le hρm measurable_const)
  have hsub : T ⊆ ⋃ j, B j := by
    intro τ hτ
    have h1 : 1 ≤ ρ τ / s := (one_le_div hs).2 (hT τ hτ)
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near h1 one_lt_two
    exact mem_iUnion.2 ⟨j, (le_div_iff₀ hs).1 hj1, ((div_lt_iff₀ hs).1 hj2).le⟩
  have hj : ∀ j, ∫⁻ τ in B j, ENNReal.ofReal ((ρ τ ^ (n + 1))⁻¹) ∂σ ≤
      C * 2 ^ n * ENNReal.ofReal s⁻¹ * 2⁻¹ ^ j := by
    intro j
    calc ∫⁻ τ in B j, ENNReal.ofReal ((ρ τ ^ (n + 1))⁻¹) ∂σ
        ≤ ∫⁻ _ in B j, ENNReal.ofReal (((2 ^ j * s) ^ (n + 1))⁻¹) ∂σ := by
          refine setLIntegral_mono' (hBm j) fun τ hτ ↦ ENNReal.ofReal_le_ofReal ?_
          gcongr
          exact hτ.1
      _ = ENNReal.ofReal (((2 ^ j * s) ^ (n + 1))⁻¹) * σ (B j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((2 ^ j * s) ^ (n + 1))⁻¹) *
          (C * ENNReal.ofReal ((2 ^ (j + 1) * s) ^ n)) := by
          gcongr
          exact (measure_mono fun τ (hτ : τ ∈ B j) ↦ hτ.2).trans (hC a ℓ hW k _ (by positivity))
      _ = C * 2 ^ n * ENNReal.ofReal s⁻¹ * 2⁻¹ ^ j := by
          have e : ((2 ^ j * s) ^ (n + 1))⁻¹ * (2 ^ (j + 1) * s) ^ n =
              2 ^ n * s⁻¹ * 2⁻¹ ^ j := by
            have h3 : ((2 : ℝ) ^ (j + 1) * s) ^ n = (2 ^ j * s) ^ n * 2 ^ n := by
              rw [← mul_pow]
              ring
            rw [h3, pow_succ, inv_pow]
            field_simp
          have h4 : ENNReal.ofReal (2⁻¹ ^ j) = (2⁻¹ : ℝ≥0∞) ^ j := by
            rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
              ENNReal.ofReal_ofNat]
          have h5 : ENNReal.ofReal (2 ^ n) = 2 ^ n := by
            rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
          rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), e,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), h4, h5]
          ring
  calc ∫⁻ τ in T, ENNReal.ofReal ((ρ τ ^ (n + 1))⁻¹) ∂σ
      ≤ ∫⁻ τ in ⋃ j, B j, ENNReal.ofReal ((ρ τ ^ (n + 1))⁻¹) ∂σ := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ τ in B j, ENNReal.ofReal ((ρ τ ^ (n + 1))⁻¹) ∂σ := lintegral_iUnion_le _ _
    _ ≤ ∑' j, C * 2 ^ n * ENNReal.ofReal s⁻¹ * 2⁻¹ ^ j := tsum_le_tsum hj
    _ = (C * 2 ^ (n + 1) : ℝ≥0) * ENNReal.ofReal s⁻¹ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      push_cast
      ring

/-- The term of a cube that is far from `T` in comparison with its size is at most twice the
integral of `1 / dist(y, T)` over the cube. -/
private lemma ofReal_pow_div_infDist_le_lintegral_cube (hd : d ≠ 0) {a : Space d} {ℓ : ℝ}
    (hℓ : 0 < ℓ) {T : Set (Space d)} (hfar : ∀ y ∈ cube a ℓ, 20 * (√d * ℓ) ≤ infDist y T)
    {g : Space d → ℝ≥0∞} (hgm : Measurable g)
    (hg : ∀ y ∈ cube a ℓ, g y = ENNReal.ofReal (infDist y T)⁻¹) :
    ENNReal.ofReal (ℓ ^ d / infDist a T) ≤ 2 * ∫⁻ y in cube a ℓ, g y := by
  have hpos : 0 < √d * ℓ := mul_pos (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd)) hℓ
  have ha := hfar _ (corner_mem_cube a hℓ.le)
  have ha0 : 0 < infDist a T := lt_of_lt_of_le (by linarith) ha
  have h1 : ∀ y ∈ cube a ℓ, ENNReal.ofReal (infDist a T)⁻¹ ≤ 2 * g y := by
    intro y hy
    have hy0 : 0 < infDist y T := lt_of_lt_of_le (by linarith) (hfar y hy)
    have h2 : infDist y T ≤ infDist a T + dist y a := infDist_le_infDist_add_dist
    have h3 := dist_le_of_mem_cube hy (corner_mem_cube a hℓ.le)
    rw [hg y hy]
    refine (ENNReal.ofReal_le_ofReal (?_ : _ ≤ 2 * (infDist y T)⁻¹)).trans_eq
      (by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat])
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ ha0 hy0]
    linarith
  calc ENNReal.ofReal (ℓ ^ d / infDist a T)
      = ∫⁻ _ in cube a ℓ, ENNReal.ofReal (infDist a T)⁻¹ := by
        rw [setLIntegral_const, volume_cube hℓ.le, div_eq_inv_mul,
          ENNReal.ofReal_mul (inv_nonneg.2 ha0.le)]
    _ ≤ ∫⁻ y in cube a ℓ, 2 * g y := setLIntegral_mono' (isCompact_cube _ _).measurableSet h1
    _ = _ := lintegral_const_mul _ hgm

/-- On a ray from `0`, the part of a set `Off ⊆ 𝔹` with `4 (1 - |y|) ≤ dist(y, T)` carries a small
integral of `r^(d-1) / dist(y, T)`. -/
private lemma lintegral_ray_indicator_inv_infDist_le {T Off : Set (Space d)}
    (hOff : ∀ y ∈ Off, ‖y‖ < 1 ∧ 4 * (1 - ‖y‖) ≤ infDist y T) (u : sphere (0 : Space d) 1) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ (Space d) - 1)) *
      Off.indicator (fun y ↦ ENNReal.ofReal (infDist y T)⁻¹) (r • (u : Space d)) ≤
      ENNReal.ofReal (1 / 2) := by
  set D : Space d → ℝ := fun y ↦ infDist y T
  set f : Space d → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (D y)⁻¹
  have hu : ‖(u : Space d)‖ = 1 := norm_eq_of_mem_sphere u
  have h1 : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ (Space d) - 1)) *
      Off.indicator f (r • (u : Space d)) ≤
      (Ico (1 - D u / 3) 1).indicator (fun _ ↦ ENNReal.ofReal (3 / 2 * (D u)⁻¹)) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    by_cases hy : r • (u : Space d) ∈ Off
    swap
    · simp [indicator_of_notMem hy]
    have hnorm : ‖r • (u : Space d)‖ = r := by
      rw [norm_smul_of_nonneg hr0.le, hu, mul_one]
    obtain ⟨hr1, h3⟩ := hOff _ hy
    rw [hnorm] at hr1 h3
    change 4 * (1 - r) ≤ D (r • (u : Space d)) at h3
    have hdist : dist (r • (u : Space d)) u = 1 - r := by
      have : r • (u : Space d) - u = (r - 1) • (u : Space d) := by module
      rw [dist_eq_norm, this, norm_smul, hu, mul_one, Real.norm_of_nonpos (by linarith)]
      ring
    have h4 : D (r • (u : Space d)) ≤ D u + dist (r • (u : Space d)) u :=
      infDist_le_infDist_add_dist
    have h5 : D u ≤ D (r • (u : Space d)) + dist (u : Space d) (r • (u : Space d)) :=
      infDist_le_infDist_add_dist
    rw [dist_comm] at h5
    rw [hdist] at h4 h5
    have : 3 * (1 - r) ≤ D u := by linarith
    have hu0 : 0 < D u := by linarith
    have hmem : r ∈ Ico (1 - D u / 3) 1 := ⟨by linarith, hr1⟩
    rw [indicator_of_mem hmem, indicator_of_mem hy]
    have h7 : f (r • (u : Space d)) ≤ ENNReal.ofReal (3 / 2 * (D u)⁻¹) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h8 : 2 / 3 * D u ≤ D (r • (u : Space d)) := by linarith
      calc (D (r • (u : Space d)))⁻¹ ≤ (2 / 3 * D u)⁻¹ := by gcongr
        _ = 3 / 2 * (D u)⁻¹ := by rw [mul_inv, inv_div]
    calc _ ≤ 1 * ENNReal.ofReal (3 / 2 * (D u)⁻¹) := by
          gcongr
          exact ENNReal.ofReal_le_one.2 (pow_le_one₀ hr0.le hr1.le)
      _ = _ := one_mul _
  calc _ ≤ ∫⁻ r in Ioi (0 : ℝ),
        (Ico (1 - D u / 3) 1).indicator (fun _ ↦ ENNReal.ofReal (3 / 2 * (D u)⁻¹)) r :=
        setLIntegral_mono' measurableSet_Ioi h1
    _ ≤ ∫⁻ r, (Ico (1 - D u / 3) 1).indicator
        (fun _ ↦ ENNReal.ofReal (3 / 2 * (D u)⁻¹)) r := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (3 / 2 * (D u)⁻¹) * ENNReal.ofReal (D u / 3) := by
        rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico, sub_sub_cancel]
    _ ≤ ENNReal.ofReal (1 / 2) := by
        have hu0 : 0 ≤ D u := infDist_nonneg
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases hu0.eq_or_lt with h0 | h0
        · simp [← h0]
        · exact le_of_eq (by field_simp)

/-- The integral of Marcinkiewicz: the sum of `ℓₖ^d / dist(T, Qₖ)` over the cubes that are far
from `T` in comparison with their size is finite. (`T` is a subset of the sphere in the
application.) -/
theorem tsum_far_cubes_lt_top (hd : 3 ≤ d) (hW : IsWhitney a ℓ) {T : Set (Space d)}
    (hne : T.Nonempty) :
    ∑' k : {k | ∀ τ ∈ T, 20 * √d * ℓ k ≤ infDist τ (cube (a k) (ℓ k))},
      ENNReal.ofReal (ℓ k ^ d / infDist (a k) T) < ∞ := by
  have hd0 : d ≠ 0 := by omega
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set F : Set ℕ := {k | ∀ τ ∈ T, 20 * √d * ℓ k ≤ infDist τ (cube (a k) (ℓ k))}
  set Off : Set (Space d) := ⋃ k ∈ F, cube (a k) (ℓ k)
  set f : Space d → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (infDist y T)⁻¹
  have hOffm : MeasurableSet Off :=
    .biUnion F.to_countable fun k _ ↦ (isCompact_cube _ _).measurableSet
  have hfm : Measurable f := (continuous_infDist_pt T).measurable.inv.ennreal_ofReal
  have hfar : ∀ k ∈ F, ∀ y ∈ cube (a k) (ℓ k), 20 * (√d * ℓ k) ≤ infDist y T := by
    intro k hk y hy
    refine (le_infDist hne).2 fun τ hτ ↦ ?_
    rw [← mul_assoc, dist_comm]
    exact (hk τ hτ).trans (infDist_le_dist_of_mem hy)
  have hterm : ∀ k ∈ F, ENNReal.ofReal (ℓ k ^ d / infDist (a k) T) ≤
      2 * ∫⁻ y in cube (a k) (ℓ k), Off.indicator f y := fun k hk ↦
    ofReal_pow_div_infDist_le_lintegral_cube hd0 (hW.pos k) (hfar k hk) (hfm.indicator hOffm)
      fun y hy ↦ indicator_of_mem (mem_biUnion hk hy : y ∈ Off) f
  have hsum : ∑' k : F, ENNReal.ofReal (ℓ k ^ d / infDist (a k) T) ≤
      2 * ∫⁻ y, Off.indicator f y := by
    calc ∑' k : F, ENNReal.ofReal (ℓ k ^ d / infDist (a k) T)
        ≤ ∑' k : F, 2 * ∫⁻ y in cube (a k) (ℓ k), Off.indicator f y :=
          tsum_le_tsum fun k ↦ hterm k k.property
      _ ≤ ∑' k, 2 * ∫⁻ y in cube (a k) (ℓ k), Off.indicator f y :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun k ↦ 2 * ∫⁻ y in cube (a k) (ℓ k), Off.indicator f y)
      _ = 2 * ∫⁻ y in ball 0 1, Off.indicator f y := by
          rw [ENNReal.tsum_mul_left,
            hW.lintegral_ball_eq_tsum volume Measure.AbsolutelyContinuous.rfl]
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  -- Polar coordinates: each ray meets `Off` in a set of small weighted length.
  have hOff : ∀ y ∈ Off, ‖y‖ < 1 ∧ 4 * (1 - ‖y‖) ≤ infDist y T := by
    intro y hy
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
    refine ⟨mem_ball_zero_iff.1 (hW.subset_ball k hyk), ?_⟩
    linarith [hW.one_sub_norm_le hyk, hfar k hk y hyk]
  have hint : ∫⁻ y, Off.indicator f y < ∞ := by
    rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume) (hfm.indicator hOffm)]
    refine lt_of_le_of_lt (lintegral_mono (lintegral_ray_indicator_inv_infDist_le hOff)) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact lt_of_le_of_lt hsum (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hint)

/-- The fat cubes have bounded overlap, so the sum of their measures is finite. -/
private lemma tsum_measure_fatCube_lt_top (hd : d ≠ 0) (hW : IsWhitney a ℓ)
    (Λ : Measure (Space d)) [IsFiniteMeasure Λ] : ∑' k, Λ (fatCube (a k) (ℓ k)) < ∞ := by
  obtain ⟨N, hN⟩ := IsWhitney.exists_encard_neighbours_le hd ((1 + 14 * √d) / 4)
  have h1 : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd)
  have hpt : ∀ z : Space d, ∀ k, z ∈ fatCube (a k) (ℓ k) →
      ∃ x ∈ cube (a k) (ℓ k), dist x z ≤ ℓ k / 4 := fun z k hz ↦ by
    simpa only [dist_comm] using exists_mem_cube_dist_le_of_mem_fatCube (hW.pos k).le hz
  have hcount : ∀ z : Space d, {j | z ∈ fatCube (a j) (ℓ j)}.encard ≤ N := by
    intro z
    rcases {j | z ∈ fatCube (a j) (ℓ j)}.eq_empty_or_nonempty with h0 | ⟨k, hk⟩
    · simp [h0]
    refine le_trans (encard_le_encard fun j hj ↦ ?_) (hN a ℓ hW k)
    obtain ⟨x, hx, hxz⟩ := hpt z j hj
    obtain ⟨y, hy, hyz⟩ := hpt z k hk
    have hj' := hW.half_le_one_sub_norm hd hj
    have hk' := hW.half_le_one_sub_norm hd hk
    have hxy : dist x y ≤ (ℓ j + ℓ k) / 4 := by
      linarith [dist_triangle_right x y z]
    have : ℓ k ≤ 14 * √d * ℓ j := by linarith
    have : ℓ j ≤ 14 * √d * ℓ k := by linarith
    have hR : (0 : ℝ) ≤ (1 + 14 * √d) / 4 := by positivity
    have key : ∀ i, ∀ w ∈ cube (a i) (ℓ i), (ℓ j + ℓ k) / 4 ≤ (1 + 14 * √d) / 4 * ℓ i →
        dist x y ≤ (1 + 14 * √d) / 4 * (1 - ‖w‖) := by
      intro i w hw hi
      refine hxy.trans (hi.trans (mul_le_mul_of_nonneg_left ?_ hR))
      exact (le_mul_of_one_le_left (hW.pos i).le h1).trans (hW.diam_le i w hw)
    exact ⟨x, hx, y, hy, key j x hx (by linarith), key k y hy (by linarith)⟩
  have hm : ∀ k, MeasurableSet (fatCube (a k) (ℓ k)) := fun _ ↦ isClosed_cthickening.measurableSet
  calc ∑' k, Λ (fatCube (a k) (ℓ k))
      = ∫⁻ z, ∑' k, (fatCube (a k) (ℓ k)).indicator 1 z ∂Λ := by
        rw [lintegral_tsum fun k ↦ (measurable_one.indicator (hm k)).aemeasurable]
        exact tsum_congr fun k ↦ (lintegral_indicator_one (hm k)).symm
    _ ≤ ∫⁻ _, (N : ℝ≥0∞) ∂Λ := by
        refine lintegral_mono fun z ↦ ?_
        have e : ∑' k, (fatCube (a k) (ℓ k)).indicator (1 : Space d → ℝ≥0∞) z =
            ∑' _ : {j | z ∈ fatCube (a j) (ℓ j)}, (1 : ℝ≥0∞) := by
          rw [tsum_subtype {j | z ∈ fatCube (a j) (ℓ j)} fun _ ↦ (1 : ℝ≥0∞)]
          rfl
        rw [e, ENNReal.tsum_set_one]
        exact ENat.toENNReal_le.2 (hcount z)
    _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (measure_lt_top _ _)

/-- A cube near to a point of the set where the part of the potential coming from far away is at
most `1 - δ` has capacity at most `C Λ(Q*) / (δ ℓ)`. -/
private lemma capacity_inter_cube_le_of_limitMeasure (hd : 3 ≤ d) (hW : IsWhitney a ℓ)
    {v : Space d → ℝ} {Λ : Measure (Space d)} (hΛ : IsLimitMeasure v Λ)
    (h1 : ∀ x ∈ A, 1 ≤ v x) (k : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ x ∈ cube (a k) (ℓ k),
      ∫ y, (1 - cubeCutoff (a k) (ℓ k) y) * quotientKernel d x y ∂Λ ≤ 1 - δ) :
    capacity (A ∩ cube (a k) (ℓ k)) ≤
      ENNReal.ofReal (4 * newtonConst d / δ / ℓ k) * Λ (fatCube (a k) (ℓ k)) := by
  have hd0 : d ≠ 0 := by omega
  have := hΛ.isFiniteMeasure
  have hl := hW.pos k
  have hc := newtonConst_pos hd
  set χ := cubeCutoff (a k) (ℓ k)
  have hnhds : ∀ᶠ y in 𝓝ˢ (cube (a k) (ℓ k)), χ y = 1 := by
    have hsub : cube (a k) (ℓ k) ⊆ thickening (ℓ k / 8) (cube (a k) (ℓ k)) :=
      self_subset_thickening (by positivity) _
    filter_upwards [isOpen_thickening.mem_nhdsSet.2 hsub] with y hy
    obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 hy
    exact cubeCutoff_eq_one hl ((infDist_le_dist_of_mem hz).trans hyz.le)
  have hcap := hΛ.capacity_le (cube (a k) (ℓ k)) (A ∩ cube (a k) (ℓ k)) χ δ
    (isCompact_cube _ _) inter_subset_right (hW.subset_ball k) (continuous_cubeCutoff _ _)
    (cubeCutoff_nonneg _ _) (cubeCutoff_le_one _ _)
    ((tsupport_cubeCutoff_subset hl).trans (hW.fatCube_subset_ball hd0 k)) hnhds
    hδ (fun x hx ↦ h1 x hx.1) hfar
  have hm : MeasurableSet (fatCube (a k) (ℓ k)) := isClosed_cthickening.measurableSet
  have hint : ∫ y, χ y / (1 - ‖y‖) ∂Λ ≤ 2 / ℓ k * Λ.real (fatCube (a k) (ℓ k)) := by
    have hpt : ∀ y, 0 ≤ χ y / (1 - ‖y‖) ∧
        χ y / (1 - ‖y‖) ≤ (fatCube (a k) (ℓ k)).indicator (fun _ ↦ 2 / ℓ k) y := by
      intro y
      by_cases h0 : χ y = 0
      · rw [h0, zero_div]
        exact ⟨le_rfl, indicator_nonneg (fun _ _ ↦ by positivity) _⟩
      have hy := mem_fatCube_of_cubeCutoff_ne_zero hl h0
      have h2 := (hW.half_le_one_sub_norm hd0 hy).1
      have h3 : 0 < 1 - ‖y‖ := by linarith
      refine ⟨div_nonneg (cubeCutoff_nonneg _ _ _) h3.le, ?_⟩
      rw [indicator_of_mem hy, div_le_div_iff₀ h3 hl]
      have h4 : χ y ≤ 1 := cubeCutoff_le_one _ _ _
      nlinarith
    calc ∫ y, χ y / (1 - ‖y‖) ∂Λ
        ≤ ∫ y, (fatCube (a k) (ℓ k)).indicator (fun _ ↦ 2 / ℓ k) y ∂Λ :=
          integral_mono_of_nonneg (ae_of_all _ fun y ↦ (hpt y).1)
            ((integrable_const _).indicator hm) (ae_of_all _ fun y ↦ (hpt y).2)
      _ = 2 / ℓ k * Λ.real (fatCube (a k) (ℓ k)) := by
          rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
  refine hcap.trans ?_
  rw [← ofReal_measureReal (measure_ne_top Λ (fatCube (a k) (ℓ k))),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2 * newtonConst d / δ * ∫ y, χ y / (1 - ‖y‖) ∂Λ
      ≤ 2 * newtonConst d / δ * (2 / ℓ k * Λ.real (fatCube (a k) (ℓ k))) := by gcongr
    _ = _ := by ring

/-- Almost every point where the boundary density is less than `1` lies in one of the sets where,
for all the small cubes near to the point, the part of the potential coming from far away is at
most `1 - 1 / (j + 1)`. -/
private lemma ae_mem_iUnion_of_density_lt_one (hd : 3 ≤ d) (hW : IsWhitney a ℓ)
    {v : Space d → ℝ} {Λ : Measure (Space d)} (hΛ : IsLimitMeasure v Λ) :
    ∃ θ : sphere (0 : Space d) 1 → ℝ≥0,
      (∀ T : Set (sphere (0 : Space d) 1), MeasurableSet T →
        ∫⁻ τ in T, θ τ ∂volume.toSphere ≤ Λ (Subtype.val '' T)) ∧
      ∀ᵐ τ : sphere (0 : Space d) 1 ∂volume.toSphere, θ τ < 1 → ∃ j m : ℕ,
        ∀ k, ℓ k < 1 / (m + 1) →
          infDist (τ : Space d) (cube (a k) (ℓ k)) ≤ 20 * √d * ℓ k → ∀ x ∈ cube (a k) (ℓ k),
            ∫ y, (1 - cubeCutoff (a k) (ℓ k) y) * quotientKernel d x y ∂Λ ≤ 1 - 1 / (j + 1) := by
  have h1d : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have : (0 : ℝ) < √d := by linarith
  obtain ⟨θ, -, hθ, hθae⟩ := hΛ.exists_density hd
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [hθae] with τ hτ hlt
  have : (θ τ : ℝ) < 1 := by exact_mod_cast hlt
  set ε : ℝ := (1 - θ τ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨η, hη, H⟩ := hτ 21 (1 / (40 * √d)) ε (by positivity) hε0
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < η / (5 * √d) by positivity)
  refine ⟨j, m, fun k hk hnear x hx ↦ ?_⟩
  have hl := hW.pos k
  have hx1 := hW.one_sub_norm_le hx
  have hx2 := hW.diam_le k x hx
  have hxη : 1 - ‖x‖ < η := by
    have := hk.trans hm
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hxτ : dist x τ ≤ 21 * (1 - ‖x‖) := by
    obtain ⟨z, hz, hzd⟩ := (isCompact_cube (a k) (ℓ k)).exists_infDist_eq_dist
      ⟨x, hx⟩ (τ : Space d)
    have : dist (τ : Space d) z ≤ 20 * √d * ℓ k := hzd ▸ hnear
    have h3 := dist_le_of_mem_cube hx hz
    have h4 := dist_triangle_right x (τ : Space d) z
    linarith
  have hψ0 : ∀ y, 0 ≤ 1 - cubeCutoff (a k) (ℓ k) y := fun y ↦
    sub_nonneg.2 (cubeCutoff_le_one _ _ _)
  have hψ1 : ∀ y, 1 - cubeCutoff (a k) (ℓ k) y ≤ 1 := fun y ↦
    sub_le_self _ (cubeCutoff_nonneg _ _ _)
  have hψz : ∀ y, dist x y < 1 / (40 * √d) * (1 - ‖x‖) →
      1 - cubeCutoff (a k) (ℓ k) y = 0 := by
    intro y hy
    have h2 : 1 / (40 * √d) * (1 - ‖x‖) ≤ ℓ k / 8 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have h3 : infDist y (cube (a k) (ℓ k)) ≤ ℓ k / 8 := by
      refine (infDist_le_dist_of_mem hx).trans ?_
      rw [dist_comm]
      linarith
    rw [cubeCutoff_eq_one hl h3, sub_self]
  have hb := H x (hW.subset_ball k hx) hxη hxτ (fun y ↦ 1 - cubeCutoff (a k) (ℓ k) y)
    (continuous_const.sub (continuous_cubeCutoff _ _)) hψ0 hψ1 hψz
  refine hb.trans ?_
  linarith

/-- The integral over a part of the sphere of one term of the series, in terms of a lower bound
for the distance to the cube. Here `C` is the constant of `exists_lintegral_infDist_pow_le`. -/
private lemma setLIntegral_term_le {C : ℝ≥0}
    (hC : ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ (T : Set (sphere (0 : Space d) 1)) (k : ℕ) (s : ℝ), 0 < s →
        (∀ τ ∈ T, s ≤ infDist (τ : Space d) (cube (a k) (ℓ k))) →
        ∫⁻ τ in T, ENNReal.ofReal ((infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d)⁻¹)
          ∂volume.toSphere ≤ C * ENNReal.ofReal s⁻¹)
    (hW : IsWhitney a ℓ) (S : Set (sphere (0 : Space d) 1)) (k : ℕ) {s : ℝ} (hs : 0 < s)
    (hsS : ∀ τ ∈ S, s ≤ infDist (τ : Space d) (cube (a k) (ℓ k))) :
    ∫⁻ τ in S, ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) *
        capacity (A ∩ cube (a k) (ℓ k)) ∂volume.toSphere ≤
      ENNReal.ofReal (ℓ k ^ 2) * (C * ENNReal.ofReal s⁻¹) *
        capacity (A ∩ cube (a k) (ℓ k)) := by
  have hm : Measurable fun τ : sphere (0 : Space d) 1 ↦
      ENNReal.ofReal ((infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d)⁻¹) :=
    ((measurable_infDist_sphere _).pow_const d).inv.ennreal_ofReal
  simp only [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg (ℓ k))]
  rw [lintegral_mul_const _ (hm.const_mul _), lintegral_const_mul _ hm]
  gcongr
  exact hC a ℓ hW S k s hs hsS

/-- The term of a cube that is near to a point of `S`, where the part of the potential coming from
far away is at most `1 - δ`, is bounded by the measure `Λ` of the fat cube. -/
private lemma setLIntegral_term_le_of_near (hd : 3 ≤ d) (hW : IsWhitney a ℓ)
    {v : Space d → ℝ} {Λ : Measure (Space d)} (hΛ : IsLimitMeasure v Λ)
    (h1 : ∀ x ∈ A, 1 ≤ v x) {C : ℝ≥0}
    (hC : ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ (T : Set (sphere (0 : Space d) 1)) (k : ℕ) (s : ℝ), 0 < s →
        (∀ τ ∈ T, s ≤ infDist (τ : Space d) (cube (a k) (ℓ k))) →
        ∫⁻ τ in T, ENNReal.ofReal ((infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d)⁻¹)
          ∂volume.toSphere ≤ C * ENNReal.ofReal s⁻¹)
    (S : Set (sphere (0 : Space d) 1)) (k : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ x ∈ cube (a k) (ℓ k),
      ∫ y, (1 - cubeCutoff (a k) (ℓ k) y) * quotientKernel d x y ∂Λ ≤ 1 - δ) :
    ∫⁻ τ in S, ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) *
        capacity (A ∩ cube (a k) (ℓ k)) ∂volume.toSphere ≤
      C * ENNReal.ofReal (4 * newtonConst d / δ) * Λ (fatCube (a k) (ℓ k)) := by
  have h1d : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have hl := hW.pos k
  have hc := newtonConst_pos hd
  have hsl : 0 < √d * ℓ k := mul_pos (by linarith) hl
  have hcapQ := capacity_inter_cube_le_of_limitMeasure hd hW hΛ h1 k hδ hfar
  refine (setLIntegral_term_le hC hW S k hsl fun τ _ ↦ hW.le_infDist k τ).trans ?_
  calc _ ≤ ENNReal.ofReal (ℓ k ^ 2) * (C * ENNReal.ofReal (√d * ℓ k)⁻¹) *
        (ENNReal.ofReal (4 * newtonConst d / δ / ℓ k) * Λ (fatCube (a k) (ℓ k))) := by
        gcongr
    _ ≤ _ := by
      have e : ℓ k ^ 2 * (√d * ℓ k)⁻¹ * (4 * newtonConst d / δ / ℓ k) ≤
          4 * newtonConst d / δ := by
        have h2 : ℓ k ^ 2 * (√d * ℓ k)⁻¹ * (4 * newtonConst d / δ / ℓ k) =
            4 * newtonConst d / δ / √d := by
          field_simp
        rw [h2]
        exact div_le_self (by positivity) h1d
      have e' := ENNReal.ofReal_le_ofReal e
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)] at e'
      calc _ = C * (ENNReal.ofReal (ℓ k ^ 2) * ENNReal.ofReal (√d * ℓ k)⁻¹ *
            ENNReal.ofReal (4 * newtonConst d / δ / ℓ k)) * Λ (fatCube (a k) (ℓ k)) := by
            ring
        _ ≤ _ := by gcongr

/-- The term of a cube that is far from all the points of `S` in comparison with its size is at
most a multiple of `ℓₖ^d / dist(S, aₖ)`. -/
private lemma setLIntegral_term_le_of_far (hd : 3 ≤ d) (hW : IsWhitney a ℓ) {C : ℝ≥0}
    (hC : ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ (T : Set (sphere (0 : Space d) 1)) (k : ℕ) (s : ℝ), 0 < s →
        (∀ τ ∈ T, s ≤ infDist (τ : Space d) (cube (a k) (ℓ k))) →
        ∫⁻ τ in T, ENNReal.ofReal ((infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d)⁻¹)
          ∂volume.toSphere ≤ C * ENNReal.ofReal s⁻¹)
    {S : Set (sphere (0 : Space d) 1)} (hne : S.Nonempty) (k : ℕ)
    (hρk : ∀ τ ∈ S, 20 * √d * ℓ k ≤ infDist (τ : Space d) (cube (a k) (ℓ k))) :
    ∫⁻ τ in S, ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) *
        capacity (A ∩ cube (a k) (ℓ k)) ∂volume.toSphere ≤
      C * ENNReal.ofReal (2 * √d ^ (d - 2)) *
        ENNReal.ofReal (ℓ k ^ d / infDist (a k) (Subtype.val '' S)) := by
  have h1d : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have hl := hW.pos k
  have hsl : 0 < √d * ℓ k := mul_pos (by linarith) hl
  have ha := corner_mem_cube (a k) hl.le
  set D := infDist (a k) (Subtype.val '' S)
  have hDlow : 20 * √d * ℓ k ≤ D := by
    refine (le_infDist (hne.image _)).2 ?_
    rintro _ ⟨τ, hτ, rfl⟩
    rw [dist_comm]
    exact (hρk τ hτ).trans (infDist_le_dist_of_mem ha)
  have hD0 : 0 < D := lt_of_lt_of_le (by linarith) hDlow
  have hs : ∀ τ ∈ S, D / 2 ≤ infDist (τ : Space d) (cube (a k) (ℓ k)) := by
    intro τ hτ
    obtain ⟨z, hz, hzd⟩ := (isCompact_cube (a k) (ℓ k)).exists_infDist_eq_dist
      ⟨_, ha⟩ (τ : Space d)
    have h2 : D ≤ dist (a k) τ := infDist_le_dist_of_mem (mem_image_of_mem _ hτ)
    have h3 := dist_le_of_mem_cube ha hz
    have h4 := dist_triangle_right (a k) (τ : Space d) z
    have h5 := hρk τ hτ
    linarith
  have hcapQ : capacity (A ∩ cube (a k) (ℓ k)) ≤ ENNReal.ofReal ((√d * ℓ k) ^ (d - 2)) := by
    rw [← capacity_closedBall hd hsl.le (a k)]
    exact capacity_mono fun y hy ↦ dist_le_of_mem_cube hy.2 ha
  refine (setLIntegral_term_le hC hW S k (by positivity) hs).trans ?_
  calc _ ≤ ENNReal.ofReal (ℓ k ^ 2) * (C * ENNReal.ofReal (D / 2)⁻¹) *
        ENNReal.ofReal ((√d * ℓ k) ^ (d - 2)) := by gcongr
    _ = _ := by
      have e : ℓ k ^ 2 * (D / 2)⁻¹ * (√d * ℓ k) ^ (d - 2) =
          2 * √d ^ (d - 2) * (ℓ k ^ d / D) := by
        have h2 : ℓ k ^ d = ℓ k ^ (d - 2) * ℓ k ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
        rw [h2, mul_pow]
        field_simp
      have e' := congrArg ENNReal.ofReal e
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * √d ^ (d - 2))] at e'
      rw [mul_assoc (C : ℝ≥0∞), ← e']
      ring

/-- To prove that `W(A, τ) < ∞` one may remove finitely many cubes from the series. -/
private lemma wienerSeries_ne_top_of_tsum_indicator_compl (hd : 3 ≤ d) (hW : IsWhitney a ℓ)
    {F : Set ℕ} (hF : F.Finite) (τ : sphere (0 : Space d) 1)
    (h : ∑' k, Fᶜ.indicator (fun k ↦
      ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) *
        capacity (A ∩ cube (a k) (ℓ k))) k ≠ ∞) :
    wienerSeries a ℓ A τ ≠ ∞ := by
  have h1d : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  set B : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (ℓ k ^ 2 / (√d * ℓ k) ^ d) * capacity (A ∩ cube (a k) (ℓ k))
  have hBsum : ∑' k, F.indicator B k ≠ ∞ := by
    rw [tsum_eq_sum (s := hF.toFinset) fun k hk ↦ indicator_of_notMem (by simpa using hk) _]
    refine ENNReal.sum_ne_top.2 fun k _ ↦ ne_top_of_le_ne_top ?_ (indicator_le_self _ _ _)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (capacity_lt_top hd ((isCompact_cube _ _).isBounded.subset inter_subset_right)).ne
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hBsum, h⟩) ?_
  rw [← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  refine tsum_le_tsum fun k ↦ ?_
  by_cases hk : k ∈ F
  · rw [indicator_of_mem hk]
    refine le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hsl : 0 < √d * ℓ k := mul_pos (by linarith) (hW.pos k)
    gcongr
    exact hW.le_infDist k τ
  · rw [indicator_of_mem (show k ∈ Fᶜ from hk)]
    exact le_add_left le_rfl

/-- Let `S` be a nonempty set of points of the sphere such that, for the cubes of side less than
`η` near to a point of `S`, the part of the potential coming from far away is at most `1 - δ`.
Then the series `W(A, τ)` is finite for almost every `τ ∈ S`: without the finitely many large cubes
it is integrable on `S`. -/
private lemma ae_restrict_wienerSeries_ne_top (hd : 3 ≤ d) (hW : IsWhitney a ℓ)
    {v : Space d → ℝ} {Λ : Measure (Space d)} (hΛ : IsLimitMeasure v Λ)
    (h1 : ∀ x ∈ A, 1 ≤ v x) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {S : Set (sphere (0 : Space d) 1)} (hne : S.Nonempty)
    (hS : ∀ τ ∈ S, ∀ k, ℓ k < η →
      infDist (τ : Space d) (cube (a k) (ℓ k)) ≤ 20 * √d * ℓ k → ∀ x ∈ cube (a k) (ℓ k),
        ∫ y, (1 - cubeCutoff (a k) (ℓ k) y) * quotientKernel d x y ∂Λ ≤ 1 - δ) :
    ∀ᵐ τ ∂(volume : Measure (Space d)).toSphere.restrict S, wienerSeries a ℓ A τ ≠ ∞ := by
  have hd0 : d ≠ 0 := by omega
  have := hΛ.isFiniteMeasure
  obtain ⟨C0, hC0⟩ := exists_lintegral_infDist_pow_le hd
  have hBig : {k | η ≤ ℓ k}.Finite := hW.finite_le_side hη
  set Big : Set ℕ := {k | η ≤ ℓ k}
  set S' : Set (Space d) := Subtype.val '' S
  set F : Set ℕ := {k | ∀ τ ∈ S', 20 * √d * ℓ k ≤ infDist τ (cube (a k) (ℓ k))}
  set g : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (ℓ k ^ d / infDist (a k) S')
  set term : ℕ → sphere (0 : Space d) 1 → ℝ≥0∞ := fun k τ ↦
    ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) *
      capacity (A ∩ cube (a k) (ℓ k))
  have htm : ∀ k, Measurable (term k) := fun k ↦
    (measurable_const.div ((measurable_infDist_sphere _).pow_const d)).ennreal_ofReal.mul_const _
  set K1 : ℝ≥0∞ := C0 * ENNReal.ofReal (4 * newtonConst d / δ)
  set K2 : ℝ≥0∞ := C0 * ENNReal.ofReal (2 * √d ^ (d - 2))
  have hbound : ∀ k ∉ Big, ∫⁻ τ in S, term k τ ∂(volume : Measure (Space d)).toSphere ≤
      K1 * Λ (fatCube (a k) (ℓ k)) + K2 * F.indicator g k := by
    intro k hk
    by_cases hkF : k ∈ F
    · refine le_add_left ?_
      rw [indicator_of_mem hkF]
      exact setLIntegral_term_le_of_far hd hW hC0 hne k
        fun τ hτ ↦ hkF _ (mem_image_of_mem _ hτ)
    · refine le_add_right ?_
      obtain ⟨τ, hτS, hτ⟩ :
          ∃ τ ∈ S, infDist (τ : Space d) (cube (a k) (ℓ k)) < 20 * √d * ℓ k := by
        by_contra! hc'
        refine hkF ?_
        rintro _ ⟨τ, hτ, rfl⟩
        exact hc' τ hτ
      exact setLIntegral_term_le_of_near hd hW hΛ h1 hC0 S k hδ
        (hS τ hτS k (not_le.1 hk) hτ.le)
  -- The series without the large cubes is integrable on `S`.
  set W' : sphere (0 : Space d) 1 → ℝ≥0∞ := fun τ ↦ ∑' k, Bigᶜ.indicator (term · τ) k
  have hW'm : ∀ k, Measurable fun τ ↦ Bigᶜ.indicator (term · τ) k := fun k ↦ by
    by_cases hk : k ∈ Bigᶜ
    · simp only [indicator_of_mem hk]
      exact htm k
    · simp only [indicator_of_notMem hk]
      exact measurable_const
  have hW'int : ∫⁻ τ in S, W' τ ∂(volume : Measure (Space d)).toSphere ≠ ∞ := by
    have hle : ∀ k, ∫⁻ τ in S, Bigᶜ.indicator (term · τ) k
        ∂(volume : Measure (Space d)).toSphere ≤
        K1 * Λ (fatCube (a k) (ℓ k)) + K2 * F.indicator g k := by
      intro k
      by_cases hk : k ∈ Bigᶜ
      · simp only [indicator_of_mem hk]
        exact hbound k hk
      · simp [indicator_of_notMem hk]
    refine ne_top_of_le_ne_top ?_ (((lintegral_tsum fun k ↦ (hW'm k).aemeasurable).trans_le
      (tsum_le_tsum hle)))
    rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_left, ← tsum_subtype F g]
    have hK1' : K1 ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have hK2' : K2 ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top hK1' (tsum_measure_fatCube_lt_top hd0 hW Λ).ne,
        ENNReal.mul_ne_top hK2' (tsum_far_cubes_lt_top hd hW (hne.image _)).ne⟩
  -- The finitely many large cubes.
  filter_upwards [ae_lt_top (Measurable.tsum hW'm) hW'int] with τ hτ
  exact wienerSeries_ne_top_of_tsum_indicator_compl hd hW hBig τ hτ.ne

/-- **Lemma 1, second half.** The Wiener-type series of an avoidable set is finite on a set of
positive measure of the sphere. -/
theorem Avoidable.wienerSeries_lt_top (hd : 3 ≤ d) (hW : IsWhitney a ℓ)
    (hcl : IsOpen (ball 0 1 \ A)) (h : Avoidable A) :
    (volume : Measure (Space d)).toSphere {τ | wienerSeries a ℓ A τ ≠ ∞} ≠ 0 := by
  obtain ⟨v, hv, hv0, hv1, hvA, hvlt⟩ := h.exists_superharmonicOn hcl
  obtain ⟨f, hf, hf0, hfs, hflim⟩ := hv.exists_tendsto_greenPotential hd hv0 hv1
  obtain ⟨Λ, hΛ⟩ := exists_isLimitMeasure hd (fun n ↦ (hf n).continuous) hf0 hfs hflim
  obtain ⟨θ, hθ, hθae⟩ := ae_mem_iUnion_of_density_lt_one (a := a) (ℓ := ℓ) hd hW hΛ
  have hθlt := hΛ.measure_density_lt_one_ne_zero hd hθ hvlt
  set σ := (volume : Measure (Space d)).toSphere
  -- The sets `T(j, m)`.
  set T : ℕ → ℕ → Set (sphere (0 : Space d) 1) := fun j m ↦
    {τ | ∀ k, ℓ k < 1 / (m + 1) → infDist (τ : Space d) (cube (a k) (ℓ k)) ≤ 20 * √d * ℓ k →
      ∀ x ∈ cube (a k) (ℓ k),
        ∫ y, (1 - cubeCutoff (a k) (ℓ k) y) * quotientKernel d x y ∂Λ ≤ 1 - 1 / (j + 1)}
  have hcover : ∀ᵐ τ ∂σ, θ τ < 1 → τ ∈ ⋃ (j) (m), T j m := by
    filter_upwards [hθae] with τ hτ hlt
    obtain ⟨j, m, h2⟩ := hτ hlt
    exact mem_iUnion₂.2 ⟨j, m, h2⟩
  obtain ⟨j, m, hTpos⟩ : ∃ j m, σ (T j m) ≠ 0 := by
    by_contra! hc
    refine hθlt ?_
    have h0 : σ (⋃ (j) (m), T j m) = 0 :=
      measure_iUnion_null fun j ↦ measure_iUnion_null fun m ↦ hc j m
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hcover, measure_eq_zero_iff_ae_notMem.1 h0] with τ h2 h3 h4
    exact h3 (h2 h4)
  have hae := ae_restrict_wienerSeries_ne_top hd hW hΛ (fun x hx ↦ (hvA x hx).ge)
    (δ := 1 / (j + 1)) (η := 1 / (m + 1)) (by positivity) (by positivity)
    (nonempty_of_measure_ne_zero hTpos) fun τ hτ ↦ hτ
  have := ae_restrict_neBot.2 hTpos
  exact frequently_ae_iff.1 (hae.frequently.filter_mono (ae_mono Measure.restrict_le_self))

/-- **Lemma 1.** A relatively closed subset `A` of the unit ball is avoidable if and only if
`W(A, τ) < ∞` for a set of points `τ` of positive measure on the sphere. -/
theorem lemma1 (hd : 3 ≤ d) (hW : IsWhitney a ℓ) (hA : A ⊆ ball 0 1)
    (hcl : IsOpen (ball 0 1 \ A)) :
    Avoidable A ↔ (volume : Measure (Space d)).toSphere {τ | wienerSeries a ℓ A τ ≠ ∞} ≠ 0 :=
  ⟨Avoidable.wienerSeries_lt_top hd hW hcl, avoidable_of_wienerSeries_lt_top hd hW hA hcl⟩

end PD
