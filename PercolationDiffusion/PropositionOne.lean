/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Admissible

/-!
# Lemma 3 and Proposition 1

The expected capacity of the obstacles in a Whitney cube, and the expected value of the Wiener-type
series, which is comparable with the Poisson balayage. The constants depend on the dimension and on
the constants in (5), (6) and (7) (in the paper: "only on dimension").
Blueprint: `blueprint/M08_LemmaThree.md`.

## Implementation notes

* In `proposition1` the density `ν` stays inside the integral over each cube; only the weight and
  `φ^(d-2)` are compared with constants.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

universe u

variable {d : ℕ} {φ ν : Space d → ℝ}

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
  have hd0 : d ≠ 0 := by omega
  have := sigmaFinite_intensity (ball (0 : Space d) 1) ν
  obtain ⟨c, hc0, hc1, hc⟩ := h.exists_radius_le
  have h1c : 0 < 1 - c := by linarith
  -- Comparison constants
  obtain ⟨C₂, hC₂0, hC₂⟩ := h.exists_comparable ((3 + c + 5 * c / (1 - c)) * (1 + c) / (1 - c))
  obtain ⟨C₁, hC₁0, hC₁⟩ := h.exists_comparable 1
  set C₃ := max C₁ 1
  have hC₃0 : 0 < C₃ := lt_max_of_lt_right one_pos
  obtain ⟨M, hM0, hM⟩ := h.exists_mul_le
  obtain ⟨c₀, hc₀, hlow⟩ := exists_mul_le_lintegral_capacity.{u} hd (5 * √d) (C₃ ^ 2) M
    (by positivity) (by positivity) hM0
  -- volume comparison
  set V : ℝ := volume.real (ball (0 : Space d) 1) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set R₀ : ℝ := √d + 5 * c * √d / (1 - c) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  set U : ℝ := C₂ ^ (d - 2) * (C₂ * (R₀ ^ d * V)) * C₃ with hU
  have hU0 : 0 ≤ U := by positivity
  set L : ℝ := C₃ ^ (d - 2) / c₀ with hL
  refine ⟨(max (max U L) 1).toNNReal, by simp, fun a ℓ hW Ω _ P N hN k x hx ↦ ?_⟩
  set Q := cube (a k) (ℓ k)
  have hℓ := hW.pos k
  have hQc : IsCompact Q := isCompact_cube _ _
  have hQb : Q ⊆ ball 0 1 := hW.subset_ball k
  have hxb := hQb hx
  have hδ {y : Space d} (hy : y ∈ ball (0 : Space d) 1) : 0 < 1 - ‖y‖ := by
    rw [mem_ball_zero_iff] at hy; linarith
  have hφ0 : ∀ p ∈ ball (0 : Space d) 1, 0 ≤ φ p := fun p hp ↦ (h.radius_pos p hp).le
  have hcomp {y z : Space d} (hy : y ∈ Q) (hz : z ∈ Q) :
      φ z ≤ C₃ * φ y ∧ ν z ≤ C₃ * ν y := by
    have hyz := dist_le_of_mem_cube hy hz
    have h1 := hC₁ y (hQb hy) z (hQb hz)
      (by rw [one_mul]; exact hyz.trans (hW.diam_le k y hy))
      (by rw [one_mul]; exact hyz.trans (hW.diam_le k z hz))
    exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hφ0 y (hQb hy))),
      h1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.intensity_nonneg y (hQb hy)))⟩
  -- the intensity of the cube
  have hΛQ : intensity (ball 0 1) ν Q = ∫⁻ y in Q, ENNReal.ofReal (ν y) := by
    rw [intensity, withDensity_apply _ hQc.measurableSet,
      Measure.restrict_restrict hQc.measurableSet, inter_eq_left.2 hQb]
  have hΛlow : ENNReal.ofReal (ν x / C₃) * ENNReal.ofReal (ℓ k ^ d) ≤
      intensity (ball 0 1) ν Q := by
    rw [hΛQ, ← volume_cube hℓ.le (a k), ← setLIntegral_const]
    refine setLIntegral_mono' hQc.measurableSet fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀' hC₃0]
    exact (hcomp hy hx).2
  have hφx := h.radius_pos x hxb
  have hνx := h.intensity_nonneg x hxb
  constructor
  · obtain ⟨K, hKb, hK, hQK⟩ := h.exists_hatSet_subset hQb hQc
    refine (lintegral_capacity_le hd isOpen_ball h.measurable_radius hφ0 hN
      (fun K hK hc ↦ h.intensity_lt_top hK hc) hQc hK hKb hQK).trans ?_
    have hp {p : Space d} (hp : p ∈ hatSet (ball 0 1) φ Q) :
        dist p x ≤ R₀ * ℓ k ∧ p ∈ ball (0 : Space d) 1 ∧ φ p ≤ C₂ * φ x ∧ ν p ≤ C₂ * ν x := by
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
    have hsub : hatSet (ball 0 1) φ Q ⊆ closedBall x (R₀ * ℓ k) := fun p hp' ↦ (hp hp').1
    have hm : MeasurableSet (hatSet (ball 0 1) φ Q) :=
      measurableSet_hatSet measurableSet_ball h.measurable_radius hQc
    have h1 : ∫⁻ p in hatSet (ball 0 1) φ Q, ENNReal.ofReal (φ p ^ (d - 2))
        ∂intensity (ball 0 1) ν ≤
        ENNReal.ofReal ((C₂ * φ x) ^ (d - 2)) *
          intensity (ball 0 1) ν (hatSet (ball 0 1) φ Q) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hm fun p hp' ↦ ENNReal.ofReal_le_ofReal ?_
      exact pow_le_pow_left₀ (hφ0 p (hp hp').2.1) (hp hp').2.2.1 _
    have h2 : intensity (ball 0 1) ν (hatSet (ball 0 1) φ Q) ≤
        ENNReal.ofReal (C₂ * ν x) * ENNReal.ofReal ((R₀ * ℓ k) ^ d * V) := by
      have hsubb : hatSet (ball 0 1) φ Q ⊆ ball 0 1 := fun p hp' ↦ (hp hp').2.1
      rw [intensity, withDensity_apply _ hm, Measure.restrict_restrict hm,
        inter_eq_left.2 hsubb]
      refine (setLIntegral_mono' hm (g := fun _ ↦ ENNReal.ofReal (C₂ * ν x))
        fun p hp' ↦ ENNReal.ofReal_le_ofReal (hp hp').2.2.2).trans ?_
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
    refine mul_le_mul' ?_ (mul_le_mul_right hΛlow _)
    exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_left _ _))
  · have hφ₀ : 0 < φ x / C₃ := div_pos hφx hC₃0
    have hν₀ : 0 ≤ ν x / C₃ := div_nonneg hνx hC₃0.le
    have hφx1 : φ x ≤ 1 - ‖x‖ := (hc x hxb).trans (mul_le_of_le_one_left (hδ hxb).le hc1.le)
    have hφ₀x : φ x / C₃ ≤ φ x := div_le_self hφx.le (le_max_right _ _)
    have hν₀x : ν x / C₃ ≤ ν x := div_le_self hνx (le_max_right _ _)
    have hb1 : φ x / C₃ ≤ 5 * √d * ℓ k := by
      rw [mul_assoc]
      exact hφ₀x.trans (hφx1.trans (hW.one_sub_norm_le hx))
    have hb2 : ℓ k ^ 2 * (φ x / C₃) ^ (d - 2) * (ν x / C₃) ≤ M := by
      have hℓx : ℓ k ≤ 1 - ‖x‖ := by
        refine le_trans (le_mul_of_one_le_left hℓ.le ?_) (hW.diam_le k x hx)
        rw [Real.one_le_sqrt]; exact_mod_cast Nat.pos_of_ne_zero hd0
      refine le_trans ?_ (hM x hxb)
      have := (hδ hxb).le
      gcongr
    have key := hlow (ball 0 1) φ ν (a k) (ℓ k) (φ x / C₃) (ν x / C₃) isOpen_ball
      (fun K hK hc ↦ h.intensity_lt_top hK hc) hℓ hQb hφ₀ hν₀ hb1 hb2
      (fun p hp ↦ by rw [div_le_iff₀' hC₃0]; exact (hcomp hp hx).1)
      (fun p hp ↦ by rw [div_le_iff₀' hC₃0]; exact (hcomp hp hx).2)
      (fun p hp ↦ by
        refine (hcomp hx hp).2.trans_eq ?_
        field_simp) P N hN
    have h4 : ENNReal.ofReal (φ x ^ (d - 2)) =
        ENNReal.ofReal L * (c₀ * ENNReal.ofReal ((φ x / C₃) ^ (d - 2))) := by
      have : (0 : ℝ) < c₀ := hc₀
      rw [← ENNReal.ofReal_coe_nnreal (p := c₀), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hL, div_pow]
      field_simp
    rw [h4, mul_assoc]
    refine mul_le_mul' ?_ key
    exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_left _ _))

/-- The capacities `cap (A_𝒫 ∩ Qₖ)` are random variables. -/
theorem aemeasurable_capacity (h : Admissible φ ν) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Space d)}
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) {Q : Set (Space d)}
    (hQ : IsCompact Q) (hQb : Q ⊆ ball 0 1) :
    AEMeasurable (fun ω ↦ capacity (archipelago (ball 0 1) φ (N ω) ∩ Q)) P := by
  have := sigmaFinite_intensity (ball 0 1) ν
  obtain ⟨K, hKb, hK, hQK⟩ := h.exists_hatSet_subset hQb hQ
  refine ⟨fun ω ↦ capFunctional (ball 0 1) φ Q (N ω),
    (measurable_capFunctional measurableSet_ball h.measurable_radius hQ).comp hN.1, ?_⟩
  filter_upwards [hN.ae_isRegularIn isOpen_ball fun K hK hc ↦ h.intensity_lt_top hK hc] with ω hω
  exact (capFunctional_eq_capacity measurableSet_ball h.measurable_radius hQ hK hKb hQK hω).symm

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
  obtain ⟨Cw, hCw, hw⟩ := IsWhitney.weight_comparable d hd0
  obtain ⟨C₁, hC₁0, hC₁⟩ := h.exists_comparable 1
  set K : ℝ≥0 := (Cw * C₁ ^ (d - 2)).toNNReal
  have hK0 : 0 < K := Real.toNNReal_pos.2 (by positivity)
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
    have hℓ := hW.pos k
    have hQc := isCompact_cube (a k) (ℓ k)
    have hQb := hW.subset_ball k
    have hx : a k ∈ cube (a k) (ℓ k) := fun i ↦ ⟨le_rfl, by linarith⟩
    set x := a k with hxa
    set Q := cube x (ℓ k) with hQ
    have hφx := h.radius_pos x (hQb hx)
    have h3' := h3 a ℓ hW P N hN k x hx
    rw [← hxa, ← hQ] at h3'
    set Λ := intensity (ball 0 1) ν Q with hΛ
    have hΛQ : Λ = ∫⁻ y in Q, ENNReal.ofReal (ν y) := by
      rw [hΛ, intensity, withDensity_apply _ hQc.measurableSet,
        Measure.restrict_restrict hQc.measurableSet, inter_eq_left.2 hQb]
    have hcomp {y z : Space d} (hy : y ∈ Q) (hz : z ∈ Q) : φ z ≤ C₁ * φ y := by
      have hyz := dist_le_of_mem_cube hy hz
      exact (hC₁ y (hQb hy) z (hQb hz)
        (by rw [one_mul]; exact hyz.trans (hW.diam_le k y hy))
        (by rw [one_mul]; exact hyz.trans (hW.diam_le k z hz))).1
    have hw0 : 0 ≤ ℓ k ^ 2 / infDist (τ : Space d) Q ^ d :=
      div_nonneg (sq_nonneg _) (pow_nonneg infDist_nonneg _)
    have hpt {y : Space d} (hy : y ∈ Q) :
        w k * ENNReal.ofReal (φ x ^ (d - 2)) * ENNReal.ofReal (ν y) ≤
          K * ENNReal.ofReal ((1 - ‖y‖ ^ 2) ^ 2 / ‖y - τ‖ ^ d * φ y ^ (d - 2) * ν y) ∧
        ENNReal.ofReal ((1 - ‖y‖ ^ 2) ^ 2 / ‖y - τ‖ ^ d * φ y ^ (d - 2) * ν y) ≤
          K * (w k * ENNReal.ofReal (φ x ^ (d - 2)) * ENNReal.ofReal (ν y)) := by
      have hνy := h.intensity_nonneg y (hQb hy)
      have hφy := h.radius_pos y (hQb hy)
      obtain ⟨hw1, hw2⟩ := hw a ℓ hW k y hy τ
      rw [← hxa, ← hQ] at hw1 hw2
      set W := ℓ k ^ 2 / infDist (τ : Space d) Q ^ d
      set B := (1 - ‖y‖ ^ 2) ^ 2 / ‖y - τ‖ ^ d
      have : 0 ≤ B := div_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)
      have e1 : φ x ^ (d - 2) ≤ C₁ ^ (d - 2) * φ y ^ (d - 2) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hφx.le (hcomp hy hx) _
      have e2 : φ y ^ (d - 2) ≤ C₁ ^ (d - 2) * φ x ^ (d - 2) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hφy.le (hcomp hx hy) _
      have hKc : (K : ℝ≥0∞) = ENNReal.ofReal (Cw * C₁ ^ (d - 2)) := rfl
      simp only [w, hKc]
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
    have hwφ : w k * ENNReal.ofReal (φ x ^ (d - 2)) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hint : ∫⁻ y in Q, w k * ENNReal.ofReal (φ x ^ (d - 2)) * ENNReal.ofReal (ν y)
        = w k * (ENNReal.ofReal (φ x ^ (d - 2)) * Λ) := by
      rw [lintegral_const_mul' _ _ hwφ, hΛQ, mul_assoc]
    have hA : w k * (ENNReal.ofReal (φ x ^ (d - 2)) * Λ) ≤ K * I k := by
      rw [← hint]
      simp only [I]
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact setLIntegral_mono' hQc.measurableSet fun y hy ↦ (hpt hy).1
    have hB : I k ≤ K * (w k * (ENNReal.ofReal (φ x ^ (d - 2)) * Λ)) := by
      rw [← hint, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact setLIntegral_mono' hQc.measurableSet fun y hy ↦ (hpt hy).2
    rw [ENNReal.coe_mul]
    constructor
    · calc w k * E k ≤ w k * (C₀ * (ENNReal.ofReal (φ x ^ (d - 2)) * Λ)) :=
            mul_le_mul_right h3'.1 _
        _ = C₀ * (w k * (ENNReal.ofReal (φ x ^ (d - 2)) * Λ)) := mul_left_comm _ _ _
        _ ≤ C₀ * (K * I k) := mul_le_mul_right hA _
        _ = C₀ * K * I k := (mul_assoc _ _ _).symm
    · calc I k ≤ K * (w k * (ENNReal.ofReal (φ x ^ (d - 2)) * Λ)) := hB
        _ ≤ K * (w k * (C₀ * E k)) := mul_le_mul_right (mul_le_mul_right h3'.2 _) _
        _ = C₀ * K * (w k * E k) := by ring
  rw [hE, hI, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨Summable.tsum_le_tsum (fun k ↦ (hterm k).1) CompleteLattice.summable
      CompleteLattice.summable, Summable.tsum_le_tsum (fun k ↦ (hterm k).2) CompleteLattice.summable
      CompleteLattice.summable⟩

end PD
