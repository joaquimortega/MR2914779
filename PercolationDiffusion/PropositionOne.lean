/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Admissible

/-!
# Lemma 3 and Proposition 1

The expected capacity of the obstacles in a Whitney cube is comparable with `φ(x)^(d-2) μ(Q)`
(`lemma3`, Lemma 3 of the paper), and the expected value of the Wiener-type series is comparable
with the Poisson balayage (`proposition1`, Proposition 1 of the paper). The constants depend on the
dimension and on the constants in (5), (6) and (7) (in the paper: "only on dimension"). The upper
bound of Lemma 3 covers the obstacles by the balls with centre in `Q̂`; the lower bound is
`exists_mul_le_lintegral_capacity`. Proposition 1 is Lemma 3 summed over the cubes.
Blueprint: `blueprint/M08_LemmaThree.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

universe u

variable {d : ℕ} {φ ν : Space d → ℝ}

/-- The intensity of a measurable subset of the ball. -/
private lemma intensity_ball_apply {Q : Set (Space d)} (hQ : MeasurableSet Q)
    (hQb : Q ⊆ ball 0 1) :
    intensity (ball 0 1) ν Q = ∫⁻ y in Q, ENNReal.ofReal (ν y) := by
  rw [intensity, withDensity_apply _ hQ, Measure.restrict_restrict hQ, inter_eq_left.2 hQb]

/-- On a Whitney cube the radius function and the density of the intensity are almost constant. -/
private lemma exists_comparable_cube (h : Admissible φ ν) :
    ∃ C : ℝ, 0 < C ∧ 1 ≤ C ∧ ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ → ∀ k,
      ∀ y ∈ cube (a k) (ℓ k), ∀ z ∈ cube (a k) (ℓ k), φ z ≤ C * φ y ∧ ν z ≤ C * ν y := by
  obtain ⟨C₁, -, hC₁⟩ := h.exists_comparable 1
  refine ⟨max C₁ 1, lt_max_of_lt_right one_pos, le_max_right _ _,
    fun a ℓ hW k y hy z hz ↦ ?_⟩
  have hQb := hW.subset_ball k
  have hyz := dist_le_of_mem_cube hy hz
  have h1 := hC₁ y (hQb hy) z (hQb hz)
    (by rw [one_mul]; exact hyz.trans (hW.diam_le k y hy))
    (by rw [one_mul]; exact hyz.trans (hW.diam_le k z hz))
  exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.radius_pos y (hQb hy)).le),
    h1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.intensity_nonneg y (hQb hy)))⟩

/-- The centres of the obstacles that meet a Whitney cube `Q` are within a multiple of the side of
`Q` from the points `x` of `Q`, and there `φ` and `ν` are at most a multiple of their values
at `x`. -/
private lemma exists_hatSet_cube_bounds (h : Admissible φ ν) (hd : d ≠ 0) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ → ∀ k,
      ∀ x ∈ cube (a k) (ℓ k), ∀ p ∈ hatSet (ball 0 1) φ (cube (a k) (ℓ k)),
        dist p x ≤ R * ℓ k ∧ p ∈ ball (0 : Space d) 1 ∧ φ p ≤ C * φ x ∧ ν p ≤ C * ν x := by
  obtain ⟨c, hc0, hc1, hc⟩ := h.exists_radius_le
  have h1c : 0 < 1 - c := by linarith
  obtain ⟨C₂, hC₂0, hC₂⟩ := h.exists_comparable ((3 + c + 5 * c / (1 - c)) * (1 + c) / (1 - c))
  have : (0 : ℝ) < √d := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd)
  set R₀ : ℝ := √d + 5 * c * √d / (1 - c) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  refine ⟨R₀, C₂, hR₀0, hC₂0, fun a ℓ hW k x hx p hp ↦ ?_⟩
  have hℓ := hW.pos k
  have hxb := hW.subset_ball k hx
  have hδ {y : Space d} (hy : y ∈ ball (0 : Space d) 1) : 0 < 1 - ‖y‖ := by
    rw [mem_ball_zero_iff] at hy; linarith
  obtain ⟨hpb, q, hqp, hqQ⟩ := hp
  rw [mem_closedBall] at hqp
  have hpq : dist p q ≤ c * (1 - ‖p‖) := by
    rw [dist_comm]; exact hqp.trans (hc p hpb)
  have hn : |‖p‖ - ‖q‖| ≤ c * (1 - ‖p‖) := by
    refine (abs_norm_sub_norm_le p q).trans ?_
    rwa [← dist_eq_norm]
  obtain ⟨hn1, hn2⟩ := abs_le.1 hn
  have hδp := hδ hpb
  have hδx := hδ hxb
  have hq5 := hW.one_sub_norm_le hqQ
  have hqd := hW.diam_le k q hqQ
  have hxd := hW.diam_le k x hx
  have hδpq : 1 - ‖p‖ ≤ (1 - ‖q‖) / (1 - c) := by
    rw [le_div_iff₀ h1c]; nlinarith
  have hℓp : √d * ℓ k ≤ (1 + c) * (1 - ‖p‖) := by nlinarith
  have hδp5 : 1 - ‖p‖ ≤ 5 * (√d * ℓ k) / (1 - c) :=
    hδpq.trans (div_le_div_of_nonneg_right hq5 h1c.le)
  have hpx : dist p x ≤ R₀ * ℓ k := by
    refine (dist_triangle p q x).trans ?_
    have h2 := dist_le_of_mem_cube hqQ hx
    have h3 : dist p q ≤ c * (5 * (√d * ℓ k) / (1 - c)) :=
      hpq.trans (mul_le_mul_of_nonneg_left hδp5 hc0.le)
    refine (add_le_add h3 h2).trans_eq ?_
    rw [hR₀]; ring
  refine ⟨hpx, hpb, ?_⟩
  set R := (3 + c + 5 * c / (1 - c)) * (1 + c) / (1 - c) with hR
  have hR1 : R₀ * ℓ k ≤ R * (1 - ‖p‖) ∧ R₀ * ℓ k ≤ R * (1 - ‖x‖) := by
    have hA : R₀ * ℓ k = (1 + 5 * c / (1 - c)) * (√d * ℓ k) := by rw [hR₀]; ring
    have h5 : 0 ≤ 5 * c / (1 - c) := div_nonneg (by positivity) h1c.le
    have hB : 1 + 5 * c / (1 - c) ≤ 3 + c + 5 * c / (1 - c) := by linarith
    have hB0 : 0 ≤ 3 + c + 5 * c / (1 - c) := by linarith
    have hRe : R = (3 + c + 5 * c / (1 - c)) * ((1 + c) / (1 - c)) := by rw [hR]; ring
    have h6 : 1 + c ≤ (1 + c) / (1 - c) := by
      rw [le_div_iff₀ h1c]; nlinarith
    have h7 : 1 ≤ (1 + c) / (1 - c) := le_trans (by linarith) h6
    constructor
    · rw [hA, hRe, mul_assoc]
      exact mul_le_mul hB (hℓp.trans (mul_le_mul_of_nonneg_right h6 hδp.le))
        (by positivity) hB0
    · rw [hA, hRe, mul_assoc]
      exact mul_le_mul hB (hxd.trans (le_mul_of_one_le_left hδx.le h7)) (by positivity) hB0
  have hxp : dist x p ≤ R₀ * ℓ k := by rwa [dist_comm]
  exact hC₂ x hxb p hpb (hxp.trans hR1.2) (hxp.trans hR1.1)

/-- The upper bound of Lemma 3. -/
private lemma exists_lintegral_capacity_cube_le (hd : 3 ≤ d) (h : Admissible φ ν) :
    ∃ U : ℝ, ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure (Space d)),
        IsPoissonProcess P N (intensity (ball 0 1) ν) → ∀ k, ∀ x ∈ cube (a k) (ℓ k),
          ∫⁻ ω, capacity (archipelago (ball 0 1) φ (N ω) ∩ cube (a k) (ℓ k)) ∂P ≤
            ENNReal.ofReal U *
              (ENNReal.ofReal (φ x ^ (d - 2)) * intensity (ball 0 1) ν (cube (a k) (ℓ k))) := by
  have hd0 : d ≠ 0 := by omega
  have := sigmaFinite_intensity (ball (0 : Space d) 1) ν
  obtain ⟨R₀, C₂, hR₀0, hC₂0, hhat⟩ := exists_hatSet_cube_bounds h hd0
  obtain ⟨C₃, hC₃0, -, hcomp⟩ := exists_comparable_cube h
  set V : ℝ := volume.real (ball (0 : Space d) 1) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set U : ℝ := C₂ ^ (d - 2) * (C₂ * (R₀ ^ d * V)) * C₃ with hU
  have hU0 : 0 ≤ U := by positivity
  refine ⟨U, fun a ℓ hW Ω _ P N hN k x hx ↦ ?_⟩
  set Q := cube (a k) (ℓ k)
  have hℓ := hW.pos k
  have hQc : IsCompact Q := isCompact_cube _ _
  have hQb : Q ⊆ ball 0 1 := hW.subset_ball k
  have hxb := hQb hx
  have hφ0 : ∀ p ∈ ball (0 : Space d) 1, 0 ≤ φ p := fun p hp ↦ (h.radius_pos p hp).le
  have hφx := h.radius_pos x hxb
  have hνx := h.intensity_nonneg x hxb
  have hΛlow : ENNReal.ofReal (ν x / C₃) * ENNReal.ofReal (ℓ k ^ d) ≤
      intensity (ball 0 1) ν Q := by
    rw [intensity_ball_apply hQc.measurableSet hQb, ← volume_cube hℓ.le (a k),
      ← setLIntegral_const]
    refine setLIntegral_mono' hQc.measurableSet fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀' hC₃0]
    exact (hcomp a ℓ hW k y hy x hx).2
  obtain ⟨K, hKb, hK, hQK⟩ := h.exists_hatSet_subset hQb hQc
  refine (lintegral_capacity_le hd isOpen_ball h.measurable_radius hφ0 hN
    (fun K hK hc ↦ h.intensity_lt_top hK hc) hQc hK hKb hQK).trans ?_
  have hp := hhat a ℓ hW k x hx
  have hsub : hatSet (ball 0 1) φ Q ⊆ closedBall x (R₀ * ℓ k) := fun p hp' ↦ (hp p hp').1
  have hm : MeasurableSet (hatSet (ball 0 1) φ Q) :=
    measurableSet_hatSet measurableSet_ball h.measurable_radius hQc
  have h1 : ∫⁻ p in hatSet (ball 0 1) φ Q, ENNReal.ofReal (φ p ^ (d - 2))
      ∂intensity (ball 0 1) ν ≤
      ENNReal.ofReal ((C₂ * φ x) ^ (d - 2)) *
        intensity (ball 0 1) ν (hatSet (ball 0 1) φ Q) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hm fun p hp' ↦ ENNReal.ofReal_le_ofReal ?_
    exact pow_le_pow_left₀ (hφ0 p (hp p hp').2.1) (hp p hp').2.2.1 _
  have h2 : intensity (ball 0 1) ν (hatSet (ball 0 1) φ Q) ≤
      ENNReal.ofReal (C₂ * ν x) * ENNReal.ofReal ((R₀ * ℓ k) ^ d * V) := by
    rw [intensity_ball_apply hm fun p hp' ↦ (hp p hp').2.1]
    refine (setLIntegral_mono' hm (g := fun _ ↦ ENNReal.ofReal (C₂ * ν x))
      fun p hp' ↦ ENNReal.ofReal_le_ofReal (hp p hp').2.2.2).trans ?_
    rw [setLIntegral_const]
    refine mul_le_mul_right ((measure_mono hsub).trans_eq ?_) _
    rw [Measure.addHaar_closedBall volume x (by positivity), finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (by positivity), hV, measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  refine h1.trans ((mul_le_mul_right h2 _).trans ?_)
  have h3 : ENNReal.ofReal ((C₂ * φ x) ^ (d - 2)) *
      (ENNReal.ofReal (C₂ * ν x) * ENNReal.ofReal ((R₀ * ℓ k) ^ d * V)) =
      ENNReal.ofReal U * (ENNReal.ofReal (φ x ^ (d - 2)) *
        (ENNReal.ofReal (ν x / C₃) * ENNReal.ofReal (ℓ k ^ d))) := by
    have hνC : 0 ≤ ν x / C₃ := div_nonneg hνx hC₃0.le
    rw [← ENNReal.ofReal_mul (mul_nonneg hC₂0.le hνx),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hνC,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hU0]
    congr 1
    rw [hU, mul_pow, mul_pow]
    field_simp
  rw [h3]
  exact mul_le_mul_right (mul_le_mul_right hΛlow _) _

/-- The lower bound of Lemma 3. -/
private lemma exists_le_lintegral_capacity_cube (hd : 3 ≤ d) (h : Admissible φ ν) :
    ∃ L : ℝ, ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure (Space d)),
        IsPoissonProcess P N (intensity (ball 0 1) ν) → ∀ k, ∀ x ∈ cube (a k) (ℓ k),
          ENNReal.ofReal (φ x ^ (d - 2)) * intensity (ball 0 1) ν (cube (a k) (ℓ k)) ≤
            ENNReal.ofReal L *
              ∫⁻ ω, capacity (archipelago (ball 0 1) φ (N ω) ∩ cube (a k) (ℓ k)) ∂P := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨c, -, hc1, hc⟩ := h.exists_radius_le
  obtain ⟨C₃, hC₃0, hC₃1, hcomp⟩ := exists_comparable_cube h
  obtain ⟨M, hM0, hM⟩ := h.exists_mul_le
  obtain ⟨c₀, hc₀, hlow⟩ := exists_mul_le_lintegral_capacity.{u} hd (5 * √d) (C₃ ^ 2) M
    (by positivity) (by positivity) hM0
  refine ⟨C₃ ^ (d - 2) / c₀, fun a ℓ hW Ω _ P N hN k x hx ↦ ?_⟩
  have hℓ := hW.pos k
  have hQb := hW.subset_ball k
  have hxb := hQb hx
  have hδ : 0 < 1 - ‖x‖ := sub_pos.2 (mem_ball_zero_iff.1 hxb)
  have hφx := h.radius_pos x hxb
  have hνx := h.intensity_nonneg x hxb
  have hφ₀ : 0 < φ x / C₃ := div_pos hφx hC₃0
  have hν₀ : 0 ≤ ν x / C₃ := div_nonneg hνx hC₃0.le
  have hφx1 : φ x ≤ 1 - ‖x‖ := (hc x hxb).trans (mul_le_of_le_one_left hδ.le hc1.le)
  have hφ₀x : φ x / C₃ ≤ φ x := div_le_self hφx.le hC₃1
  have hν₀x : ν x / C₃ ≤ ν x := div_le_self hνx hC₃1
  have hb1 : φ x / C₃ ≤ 5 * √d * ℓ k := by
    rw [mul_assoc]
    exact hφ₀x.trans (hφx1.trans (hW.one_sub_norm_le hx))
  have hb2 : ℓ k ^ 2 * (φ x / C₃) ^ (d - 2) * (ν x / C₃) ≤ M := by
    have hℓx : ℓ k ≤ 1 - ‖x‖ := by
      refine le_trans (le_mul_of_one_le_left hℓ.le ?_) (hW.diam_le k x hx)
      rw [Real.one_le_sqrt]; exact_mod_cast Nat.pos_of_ne_zero hd0
    refine le_trans ?_ (hM x hxb)
    have := hδ.le
    gcongr
  have key := hlow (ball 0 1) φ ν (a k) (ℓ k) (φ x / C₃) (ν x / C₃) isOpen_ball
    (fun K hK hc ↦ h.intensity_lt_top hK hc) hℓ hQb hφ₀ hν₀ hb1 hb2
    (fun p hp ↦ by rw [div_le_iff₀' hC₃0]; exact (hcomp a ℓ hW k p hp x hx).1)
    (fun p hp ↦ by rw [div_le_iff₀' hC₃0]; exact (hcomp a ℓ hW k p hp x hx).2)
    (fun p hp ↦ by
      refine (hcomp a ℓ hW k x hx p hp).2.trans_eq ?_
      field_simp) P N hN
  have h4 : ENNReal.ofReal (φ x ^ (d - 2)) =
      ENNReal.ofReal (C₃ ^ (d - 2) / c₀) * (c₀ * ENNReal.ofReal ((φ x / C₃) ^ (d - 2))) := by
    have : (0 : ℝ) < c₀ := hc₀
    rw [← ENNReal.ofReal_coe_nnreal (p := c₀), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow]
    field_simp
  rw [h4, mul_assoc]
  exact mul_le_mul_right key _

/-- **Lemma 3.** `𝔼 [cap (A_𝒫 ∩ Q)] ∼ φ(x)^(d-2) μ(Q)` for the Whitney cubes `Q` and the points
`x ∈ Q`. The constant does not depend on the Whitney decomposition nor on the process. -/
theorem lemma3 (hd : 3 ≤ d) (h : Admissible φ ν) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure (Space d)),
        IsPoissonProcess P N (intensity (ball 0 1) ν) → ∀ k, ∀ x ∈ cube (a k) (ℓ k),
          ∫⁻ ω, capacity (archipelago (ball 0 1) φ (N ω) ∩ cube (a k) (ℓ k)) ∂P ≤
              C * (ENNReal.ofReal (φ x ^ (d - 2)) * intensity (ball 0 1) ν (cube (a k) (ℓ k))) ∧
            ENNReal.ofReal (φ x ^ (d - 2)) * intensity (ball 0 1) ν (cube (a k) (ℓ k)) ≤
              C * ∫⁻ ω, capacity (archipelago (ball 0 1) φ (N ω) ∩ cube (a k) (ℓ k)) ∂P := by
  obtain ⟨U, hU⟩ := exists_lintegral_capacity_cube_le.{u} hd h
  obtain ⟨L, hL⟩ := exists_le_lintegral_capacity_cube.{u} hd h
  refine ⟨(max (max U L) 1).toNNReal, by simp, fun a ℓ hW Ω _ P N hN k x hx ↦ ⟨?_, ?_⟩⟩
  · exact (hU a ℓ hW P N hN k x hx).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_left _ _))) _)
  · exact (hL a ℓ hW P N hN k x hx).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_left _ _))) _)

/-- The capacities `cap (A_𝒫 ∩ Qₖ)` are random variables. -/
theorem aemeasurable_capacity (h : Admissible φ ν) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Space d)}
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) {Q : Set (Space d)}
    (hQ : IsCompact Q) (hQb : Q ⊆ ball 0 1) :
    AEMeasurable (fun ω ↦ capacity (archipelago (ball 0 1) φ (N ω) ∩ Q)) P := by
  have := sigmaFinite_intensity (ball 0 1) ν
  obtain ⟨K, hKb, hK, hQK⟩ := h.exists_hatSet_subset hQb hQ
  exact hN.aemeasurable_capacity_archipelago isOpen_ball h.measurable_radius
    (fun K hK hc ↦ h.intensity_lt_top hK hc) hQ hK hKb hQK

/-- On a Whitney cube `Q` the weight `ℓ² / dist(τ, Q)^d` times `φ(x)^(d-2) μ(Q)` is comparable
with the integral over `Q` of the integrand of the balayage, where `x` is the corner of `Q`. -/
private lemma exists_weight_mul_intensity_comparable (hd : d ≠ 0) (h : Admissible φ ν) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ → ∀ k,
      ∀ τ : sphere (0 : Space d) 1,
        ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) *
              (ENNReal.ofReal (φ (a k) ^ (d - 2)) *
                intensity (ball 0 1) ν (cube (a k) (ℓ k))) ≤
            K * ∫⁻ y in cube (a k) (ℓ k), ENNReal.ofReal
              ((1 - ‖y‖ ^ 2) ^ 2 / ‖y - τ‖ ^ d * φ y ^ (d - 2) * ν y) ∧
          ∫⁻ y in cube (a k) (ℓ k), ENNReal.ofReal
              ((1 - ‖y‖ ^ 2) ^ 2 / ‖y - τ‖ ^ d * φ y ^ (d - 2) * ν y) ≤
            K * (ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) *
              (ENNReal.ofReal (φ (a k) ^ (d - 2)) *
                intensity (ball 0 1) ν (cube (a k) (ℓ k)))) := by
  obtain ⟨Cw, hCw, hw⟩ := IsWhitney.weight_comparable d hd
  obtain ⟨C₁, hC₁0, -, hcomp⟩ := exists_comparable_cube h
  set K : ℝ≥0 := (Cw * C₁ ^ (d - 2)).toNNReal
  refine ⟨K, Real.toNNReal_pos.2 (by positivity), fun a ℓ hW k τ ↦ ?_⟩
  have hℓ := hW.pos k
  have hQc := isCompact_cube (a k) (ℓ k)
  have hQb := hW.subset_ball k
  have hx : a k ∈ cube (a k) (ℓ k) := corner_mem_cube _ hℓ.le
  have hcomp' := hcomp a ℓ hW k
  have hw' := hw a ℓ hW k
  set x := a k
  set Q := cube x (ℓ k)
  have hφx := h.radius_pos x (hQb hx)
  set w : ℝ≥0∞ := ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) Q ^ d) with hwdef
  have hw0 : 0 ≤ ℓ k ^ 2 / infDist (τ : Space d) Q ^ d :=
    div_nonneg (sq_nonneg _) (pow_nonneg infDist_nonneg _)
  have hpt {y : Space d} (hy : y ∈ Q) :
      w * ENNReal.ofReal (φ x ^ (d - 2)) * ENNReal.ofReal (ν y) ≤
        K * ENNReal.ofReal ((1 - ‖y‖ ^ 2) ^ 2 / ‖y - τ‖ ^ d * φ y ^ (d - 2) * ν y) ∧
      ENNReal.ofReal ((1 - ‖y‖ ^ 2) ^ 2 / ‖y - τ‖ ^ d * φ y ^ (d - 2) * ν y) ≤
        K * (w * ENNReal.ofReal (φ x ^ (d - 2)) * ENNReal.ofReal (ν y)) := by
    have hνy := h.intensity_nonneg y (hQb hy)
    have hφy := h.radius_pos y (hQb hy)
    obtain ⟨hw1, hw2⟩ := hw' y hy τ
    set W := ℓ k ^ 2 / infDist (τ : Space d) Q ^ d
    set B := (1 - ‖y‖ ^ 2) ^ 2 / ‖y - τ‖ ^ d
    have : 0 ≤ B := div_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)
    have e1 : φ x ^ (d - 2) ≤ C₁ ^ (d - 2) * φ y ^ (d - 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hφx.le (hcomp' y hy x hx).1 _
    have e2 : φ y ^ (d - 2) ≤ C₁ ^ (d - 2) * φ x ^ (d - 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hφy.le (hcomp' x hx y hy).1 _
    have hKc : (K : ℝ≥0∞) = ENNReal.ofReal (Cw * C₁ ^ (d - 2)) := rfl
    simp only [hwdef, hKc]
    rw [← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    constructor
    · refine ENNReal.ofReal_le_ofReal ?_
      calc W * φ x ^ (d - 2) * ν y
          ≤ (Cw * B) * (C₁ ^ (d - 2) * φ y ^ (d - 2)) * ν y := by
            refine mul_le_mul_of_nonneg_right ?_ hνy
            exact mul_le_mul hw1 e1 (by positivity) (by positivity)
        _ = Cw * C₁ ^ (d - 2) * (B * φ y ^ (d - 2) * ν y) := by ring
    · refine ENNReal.ofReal_le_ofReal ?_
      calc B * φ y ^ (d - 2) * ν y
          ≤ (Cw * W) * (C₁ ^ (d - 2) * φ x ^ (d - 2)) * ν y := by
            refine mul_le_mul_of_nonneg_right ?_ hνy
            exact mul_le_mul hw2 e2 (by positivity) (by positivity)
        _ = Cw * C₁ ^ (d - 2) * (W * φ x ^ (d - 2) * ν y) := by ring
  have hwφ : w * ENNReal.ofReal (φ x ^ (d - 2)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hint : ∫⁻ y in Q, w * ENNReal.ofReal (φ x ^ (d - 2)) * ENNReal.ofReal (ν y)
      = w * (ENNReal.ofReal (φ x ^ (d - 2)) * intensity (ball 0 1) ν Q) := by
    rw [lintegral_const_mul' _ _ hwφ, intensity_ball_apply hQc.measurableSet hQb, mul_assoc]
  rw [← hint]
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact setLIntegral_mono' hQc.measurableSet fun y hy ↦ (hpt hy).1
  · rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact setLIntegral_mono' hQc.measurableSet fun y hy ↦ (hpt hy).2

/-- **Proposition 1.** `𝔼 [W(A_𝒫, τ)] ∼ ∫_𝔹 (1 - |x|²)² / |τ - x|^d φ(x)^(d-2) ν(x) dx`, with a
constant that does not depend on the point `τ` of the sphere. -/
theorem proposition1 (hd : 3 ≤ d) (h : Admissible φ ν) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure (Space d)),
        IsPoissonProcess P N (intensity (ball 0 1) ν) → ∀ τ : sphere (0 : Space d) 1,
          ∫⁻ ω, wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ∂P ≤ C * balayage φ ν τ ∧
            balayage φ ν τ ≤ C * ∫⁻ ω, wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ∂P := by
  have hd0 : d ≠ 0 := by omega
  obtain ⟨C₀, hC₀, h3⟩ := lemma3.{u} hd h
  obtain ⟨K, hK0, hK⟩ := exists_weight_mul_intensity_comparable hd0 h
  refine ⟨C₀ * K, mul_pos hC₀ hK0, fun a ℓ hW Ω _ P N hN τ ↦ ?_⟩
  let w : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d)
  let E : ℕ → ℝ≥0∞ := fun k ↦
    ∫⁻ ω, capacity (archipelago (ball 0 1) φ (N ω) ∩ cube (a k) (ℓ k)) ∂P
  let I : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x in cube (a k) (ℓ k),
    ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ 2 / ‖x - τ‖ ^ d * φ x ^ (d - 2) * ν x)
  have hE : ∫⁻ ω, wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ∂P
      = ∑' k, w k * E k := by
    have hm (k : ℕ) := aemeasurable_capacity h hN (isCompact_cube (a k) (ℓ k)) (hW.subset_ball k)
    unfold wienerSeries
    rw [lintegral_tsum fun k ↦ (hm k).const_mul _]
    exact tsum_congr fun k ↦ lintegral_const_mul'' _ (hm k)
  have hI : balayage φ ν τ = ∑' k, I k :=
    hW.lintegral_ball_eq_tsum volume Measure.AbsolutelyContinuous.rfl _
  have hterm (k : ℕ) : w k * E k ≤ (C₀ * K : ℝ≥0) * I k ∧ I k ≤ (C₀ * K : ℝ≥0) * (w k * E k) := by
    have h3' := h3 a ℓ hW P N hN k (a k) (corner_mem_cube _ (hW.pos k).le)
    obtain ⟨hA, hB⟩ := hK a ℓ hW k τ
    set M := ENNReal.ofReal (φ (a k) ^ (d - 2)) * intensity (ball 0 1) ν (cube (a k) (ℓ k))
    rw [ENNReal.coe_mul]
    constructor
    · calc w k * E k ≤ w k * (C₀ * M) := mul_le_mul_right h3'.1 _
        _ = C₀ * (w k * M) := mul_left_comm _ _ _
        _ ≤ C₀ * (K * I k) := mul_le_mul_right hA _
        _ = C₀ * K * I k := (mul_assoc _ _ _).symm
    · calc I k ≤ K * (w k * M) := hB
        _ ≤ K * (w k * (C₀ * E k)) := mul_le_mul_right (mul_le_mul_right h3'.2 _) _
        _ = C₀ * K * (w k * E k) := by ring
  rw [hE, hI, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨Summable.tsum_le_tsum (fun k ↦ (hterm k).1) CompleteLattice.summable
      CompleteLattice.summable, Summable.tsum_le_tsum (fun k ↦ (hterm k).2) CompleteLattice.summable
      CompleteLattice.summable⟩

end PD
