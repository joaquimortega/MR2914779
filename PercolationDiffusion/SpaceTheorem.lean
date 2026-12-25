/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.RandomSeries
public import PercolationDiffusion.SpaceAdmissible
public import PercolationDiffusion.SpaceWiener

/-!
# Percolation diffusion in space

Section 5 of the paper: the estimates (22) and (23) and the criterion for percolation diffusion in
`ℝᵈ`. Blueprint: `blueprint/M11_Space.md`, Part B.

## Implementation notes

* SIMPLIFICATION. In (23) the cubes with `j = 0` are not treated separately: every cube `Q_q`
  contains a cube of half the side outside the unit ball (one coordinate of the index is not `1`).
* In the radial case `φ₀` need not be measurable on the whole line; it is replaced by
  `t ↦ φ₀ ‖t • e‖`, which agrees with it on `[0, ∞)`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

universe u

variable {d : ℕ} {φ ν : Space d → ℝ}

/-- **(22)**: `𝔼 [cap (A_𝒫 ∩ Qₖ)] ∼ φ(x)^(d-2) μ(Qₖ)` for `x ∈ Qₖ`. -/
theorem AdmissibleInSpace.lintegral_capacity (hd : 3 ≤ d) (h : AdmissibleInSpace φ ν) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      (N : Ω → Measure (Space d)), IsPoissonProcess P N (intensity univ ν) →
        ∀ q, ∀ x ∈ cube (spaceCorner q) (3 ^ q.1),
          ∫⁻ ω, capacity (archipelago univ φ (N ω) ∩ cube (spaceCorner q) (3 ^ q.1)) ∂P ≤
              C * (ENNReal.ofReal (φ x ^ (d - 2)) *
                intensity univ ν (cube (spaceCorner q) (3 ^ q.1))) ∧
            ENNReal.ofReal (φ x ^ (d - 2)) * intensity univ ν (cube (spaceCorner q) (3 ^ q.1)) ≤
              C * ∫⁻ ω, capacity (archipelago univ φ (N ω) ∩ cube (spaceCorner q) (3 ^ q.1))
                ∂P := by
  obtain ⟨C₀, hC₀, hcmp⟩ := h.exists_comparable_hatSet
  obtain ⟨M, hM, hMb⟩ := h.exists_mul_le
  obtain ⟨c, b, hc0, -, hb, hr⟩ := h.exists_radius_le
  set C₁ : ℝ := max C₀ 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  have hC₁0 : 0 < C₁ := one_pos.trans_le hC₁
  set B : ℝ := 3 / 2 * √d * c + b + 1
  have hB : 0 < B := by positivity
  obtain ⟨cl, hcl, hlow⟩ := exists_mul_le_lintegral_capacity.{u} hd B (C₁ ^ 2) M hB
    (pow_pos hC₁0 _) hM
  set U : ℝ≥0∞ := ENNReal.ofReal (C₁ ^ (d - 2)) *
    (ENNReal.ofReal (C₁ ^ 2 * C₁ ^ d) * volume (closedBall (0 : Space d) 1))
  set L : ℝ≥0∞ := ENNReal.ofReal (C₁ ^ (d - 2)) * (cl : ℝ≥0∞)⁻¹
  have hU : U ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)
  have hcl0 : (cl : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hcl.ne'
  have hL : L ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hcl0)
  have hUL : U + L ≠ ∞ := ENNReal.add_ne_top.2 ⟨hU, hL⟩
  refine ⟨(U + L).toNNReal + 1, add_pos_of_nonneg_of_pos zero_le one_pos,
    fun P N hN q x hx ↦ ?_⟩
  have hUC : U ≤ ((U + L).toNNReal + 1 : ℝ≥0) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hUL]
    exact le_add_right le_self_add
  have hLC : L ≤ ((U + L).toNNReal + 1 : ℝ≥0) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hUL]
    exact le_add_right le_add_self
  set Q := cube (spaceCorner q) (3 ^ q.1) with hQ
  set s : ℝ := 3 ^ q.1
  have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hs0 : 0 < s := by positivity
  have hQc : IsCompact Q := isCompact_cube _ _
  have hφ := (h.radius_pos x).le
  have hν := h.intensity_nonneg x
  -- the comparison with the values at `x`
  have hcmp' : ∀ p ∈ hatSet univ φ Q ∪ Q,
      φ p ≤ C₁ * φ x ∧ φ x ≤ C₁ * φ p ∧ ν p ≤ C₁ * ν x ∧ ν x ≤ C₁ * ν p ∧ dist p x ≤ C₁ * s := by
    intro p hp
    obtain ⟨a1, a2, a3, a4, a5⟩ := hcmp q x hx p hp
    have hle : C₀ ≤ C₁ := le_max_left _ _
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right hle hφ),
      a2.trans (mul_le_mul_of_nonneg_right hle (h.radius_pos p).le),
      a3.trans (mul_le_mul_of_nonneg_right hle hν),
      a4.trans (mul_le_mul_of_nonneg_right hle (h.intensity_nonneg p)),
      a5.trans (mul_le_mul_of_nonneg_right hle hs0.le)⟩
  have hΛ : intensity univ ν = volume.withDensity fun y ↦ ENNReal.ofReal (ν y) := by
    rw [intensity, Measure.restrict_univ]
  have := sigmaFinite_intensity (univ : Set (Space d)) ν
  have hfin : ∀ K ⊆ (univ : Set (Space d)), IsCompact K → intensity univ ν K < ∞ :=
    fun K _ hK ↦ h.intensity_lt_top hK
  constructor
  · obtain ⟨K, hK, hsub⟩ := h.exists_hatSet_subset hQc
    have hm := measurableSet_hatSet MeasurableSet.univ h.measurable_radius hQc
    refine (lintegral_capacity_le hd isOpen_univ h.measurable_radius
      (fun p _ ↦ (h.radius_pos p).le) hN hfin hQc hK (subset_univ _) hsub).trans ?_
    have h1 : ∫⁻ p in hatSet univ φ Q, ENNReal.ofReal (φ p ^ (d - 2)) ∂intensity univ ν ≤
        ENNReal.ofReal ((C₁ * φ x) ^ (d - 2)) * intensity univ ν (hatSet univ φ Q) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono measurable_const fun p hp ↦ ENNReal.ofReal_le_ofReal ?_
      exact pow_le_pow_left₀ (h.radius_pos p).le (hcmp' p (Or.inl hp)).1 _
    have h2 : intensity univ ν (hatSet univ φ Q) ≤
        ENNReal.ofReal (C₁ ^ 2 * C₁ ^ d) * volume (closedBall (0 : Space d) 1) *
          intensity univ ν Q := by
      have h3 : intensity univ ν (hatSet univ φ Q) ≤
          ENNReal.ofReal (C₁ * ν x) * volume (closedBall x (C₁ * s)) := by
        rw [hΛ, withDensity_apply _ hm, ← setLIntegral_const]
        refine (setLIntegral_mono measurable_const fun p hp ↦
          ENNReal.ofReal_le_ofReal (hcmp' p (Or.inl hp)).2.2.1).trans
          (lintegral_mono_set fun p hp ↦ (hcmp' p (Or.inl hp)).2.2.2.2)
      have h4 : ENNReal.ofReal (ν x / C₁) * ENNReal.ofReal (s ^ d) ≤ intensity univ ν Q := by
        rw [← volume_cube hs0.le (spaceCorner q), ← hQ, hΛ,
          withDensity_apply _ hQc.measurableSet, ← setLIntegral_const]
        refine setLIntegral_mono h.measurable_intensity.ennreal_ofReal fun p hp ↦
          ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀' hC₁0]
        exact (hcmp' p (Or.inr hp)).2.2.2.1
      refine h3.trans (le_trans (le_of_eq ?_) (mul_le_mul_right h4 _))
      rw [Measure.addHaar_closedBall' volume x (by positivity), finrank_euclideanSpace_fin,
        mul_right_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_pow]
      field_simp
    refine h1.trans ((mul_le_mul_right h2 _).trans ?_)
    calc ENNReal.ofReal ((C₁ * φ x) ^ (d - 2)) *
          (ENNReal.ofReal (C₁ ^ 2 * C₁ ^ d) * volume (closedBall (0 : Space d) 1) *
            intensity univ ν Q)
        = U * (ENNReal.ofReal (φ x ^ (d - 2)) * intensity univ ν Q) := by
          rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hC₁0.le _)]
          simp only [U]; ring
      _ ≤ _ := mul_le_mul_left hUC _
  · have h1 := hlow univ φ ν (spaceCorner q) s (φ x / C₁) (ν x / C₁) isOpen_univ hfin hs0
      (subset_univ _) (div_pos (h.radius_pos x) hC₁0) (div_nonneg hν hC₁0.le) ?_ ?_ ?_ ?_ ?_
      P N hN
    · rw [← hQ] at h1
      have e : ENNReal.ofReal (φ x ^ (d - 2)) =
          ENNReal.ofReal (C₁ ^ (d - 2)) * ENNReal.ofReal ((φ x / C₁) ^ (d - 2)) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hC₁0.le _), ← mul_pow, mul_div_cancel₀ _ hC₁0.ne']
      calc ENNReal.ofReal (φ x ^ (d - 2)) * intensity univ ν Q
          = L * (cl * ENNReal.ofReal ((φ x / C₁) ^ (d - 2)) * intensity univ ν Q) := by
            rw [e]
            simp only [L]
            rw [mul_assoc (cl : ℝ≥0∞), mul_assoc (ENNReal.ofReal _) (cl : ℝ≥0∞)⁻¹,
              ← mul_assoc (cl : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hcl0 ENNReal.coe_ne_top,
              one_mul, mul_assoc]
        _ ≤ _ := mul_le_mul' hLC h1
    · have h2 := (norm_bounds_of_mem_spaceCube hx).2
      change ‖x‖ ≤ 3 / 2 * √d * s at h2
      refine (div_le_self hφ hC₁).trans ((hr x).trans ?_)
      have h3 : c * ‖x‖ ≤ c * (3 / 2 * √d * s) := mul_le_mul_of_nonneg_left h2 hc0
      have h4 : b ≤ b * s := le_mul_of_one_le_right hb hs1
      simp only [B]
      linear_combination h3 + h4 + hs0.le
    · refine le_trans ?_ (hMb q x hx)
      change s ^ 2 * (φ x / C₁) ^ (d - 2) * (ν x / C₁) ≤ s ^ 2 * φ x ^ (d - 2) * ν x
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg hφ hC₁0.le) (div_le_self hφ hC₁) _) (sq_nonneg _))
        (div_le_self hν hC₁) (div_nonneg hν hC₁0.le)
        (mul_nonneg (sq_nonneg _) (pow_nonneg hφ _))
    · intro p hp
      rw [div_le_iff₀' hC₁0]
      exact (hcmp' p (Or.inr hp)).2.1
    · intro p hp
      rw [div_le_iff₀' hC₁0]
      exact (hcmp' p (Or.inr hp)).2.2.2.1
    · intro p hp
      refine (hcmp' p (Or.inr hp)).2.2.1.trans_eq ?_
      field_simp

/-- A cube of Section 5 contains a cube of half the side outside the unit ball. -/
private theorem exists_subcube (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}) :
    ∃ b : Space d, cube b (3 ^ q.1 / 2) ⊆ cube (spaceCorner q) (3 ^ q.1) ∩ (ball 0 1)ᶜ := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 q.2.property
  set s : ℝ := 3 ^ q.1
  have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
  set a := spaceCorner q
  have hai : a i = s * (((q.2.val i : ℕ) : ℝ) - 3 / 2) := rfl
  have hm : (q.2.val i : ℕ) = 0 ∨ (q.2.val i : ℕ) = 2 := by
    have h1 : (q.2.val i : ℕ) ≠ 1 := fun h ↦ hi (Fin.ext h)
    have h2 := (q.2.val i).isLt
    omega
  set t : ℝ := if (q.2.val i : ℕ) = 2 then s / 2 else 0 with ht
  have ht0 : 0 ≤ t ∧ t ≤ s / 2 := by
    rw [ht]; split_ifs <;> constructor <;> linarith
  refine ⟨WithLp.toLp 2 fun k ↦ (if k = i then a i + t else a k : ℝ), fun x hx ↦ ⟨fun k ↦ ?_, ?_⟩⟩
  · have h1 := hx k
    by_cases hk : k = i
    · subst hk
      simp only [↓reduceIte] at h1
      constructor <;> linarith [h1.1, h1.2]
    · simp only [hk, ↓reduceIte] at h1
      constructor <;> linarith [h1.1, h1.2]
  · rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
    have h1 := hx i
    simp only [↓reduceIte] at h1
    have h2 : s ≤ |x i| := by
      rcases hm with h | h
      · have e : t = 0 := ite_eq_right (by omega)
        rw [h, Nat.cast_zero] at hai
        rw [abs_of_nonpos (by linarith [h1.2])]
        linarith [h1.2]
      · have e : t = s / 2 := ite_eq_left h
        rw [h] at hai
        push_cast at hai
        rw [abs_of_nonneg (by linarith [h1.1])]
        linarith [h1.1]
    have h3 := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at h3
    linarith

/-- The comparison of the sum over the cubes with the integral of (23). -/
private theorem exists_tsum_comparable (h : AdmissibleInSpace φ ν) (hd : d ≠ 0) (m : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      (∑' q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}, ∫⁻ x in cube (spaceCorner q) (3 ^ q.1),
          ENNReal.ofReal ((φ x / 3 ^ q.1) ^ m * ν x)) ≤
        K * ∫⁻ x in (ball (0 : Space d) 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ m * ν x) ∧
      ∫⁻ x in (ball (0 : Space d) 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ m * ν x) ≤
        K * ∑' q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}, ∫⁻ x in cube (spaceCorner q) (3 ^ q.1),
          ENNReal.ofReal ((φ x / 3 ^ q.1) ^ m * ν x) := by
  obtain ⟨C₀, hC₀, hcmp⟩ := h.exists_comparable_hatSet
  obtain ⟨C₂, -, hz⟩ := h.exists_le_zero (3 / 2 * √d)
  set C : ℝ := max (max C₀ C₂) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hC₀C : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂C : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hsd : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd)
  set D : ℝ := 3 / 2 * √d with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  have hD0 : 0 < D := one_pos.trans_le hD1
  have hφ := fun x ↦ (h.radius_pos x).le
  have hν := h.intensity_nonneg
  set f : Space d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((φ x / ‖x‖) ^ m * ν x)
  have hfm : Measurable f :=
    (((h.measurable_radius.div measurable_norm).pow_const _).mul
      h.measurable_intensity).ennreal_ofReal
  set T : ℕ × {m : Fin d → Fin 3 // m ≠ 1} → ℝ≥0∞ := fun q ↦
    ∫⁻ x in cube (spaceCorner q) (3 ^ q.1), ENNReal.ofReal ((φ x / 3 ^ q.1) ^ m * ν x) with hT
  set K₁ : ℝ := 2 ^ d * (C ^ 2) ^ m * C ^ 2 * D ^ m
  set K₂ : ℝ := 2 ^ m + (C ^ 2) ^ m * C ^ 2
  have hK₁ : 0 ≤ K₁ := by positivity
  -- the values on one cube
  have hcube : ∀ (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}), ∀ x ∈ cube (spaceCorner q) (3 ^ q.1),
      ∀ y ∈ cube (spaceCorner q) (3 ^ q.1), φ y ≤ C * φ x ∧ ν y ≤ C * ν x := by
    intro q x hx y hy
    obtain ⟨a1, -, a3, -, -⟩ := hcmp q x hx y (Or.inr hy)
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right hC₀C (hφ x)),
      a3.trans (mul_le_mul_of_nonneg_right hC₀C (hν x))⟩
  have hmem : ∀ (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}),
      spaceCorner q ∈ cube (spaceCorner q) (3 ^ q.1) := fun q i ↦
    ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  have hTlow : ∀ q, T q ≤ ENNReal.ofReal K₁ *
      ∫⁻ x in cube (spaceCorner q) (3 ^ q.1), (ball (0 : Space d) 1)ᶜ.indicator f x := by
    intro q
    set s : ℝ := 3 ^ q.1 with hs
    have hs0 : 0 < s := by positivity
    set a := spaceCorner q
    have ha : a ∈ cube a s := hmem q
    set u : ℝ := (φ a / s) ^ m * ν a
    have hu : 0 ≤ u := mul_nonneg (pow_nonneg (div_nonneg (hφ a) hs0.le) _) (hν a)
    have h1 : T q ≤ ENNReal.ofReal (C ^ m * C * u) * ENNReal.ofReal (s ^ d) := by
      rw [← volume_cube hs0.le a, ← setLIntegral_const]
      refine setLIntegral_mono measurable_const fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
      obtain ⟨b1, b2⟩ := hcube q a ha x hx
      calc (φ x / s) ^ m * ν x ≤ (C * φ a / s) ^ m * (C * ν a) :=
            mul_le_mul (pow_le_pow_left₀ (div_nonneg (hφ x) hs0.le)
              (div_le_div_of_nonneg_right b1 hs0.le) _) b2 (hν x)
              (pow_nonneg (div_nonneg (mul_nonneg hC0.le (hφ a)) hs0.le) _)
        _ = C ^ m * C * u := by simp only [u, mul_div_assoc, mul_pow]; ring
    obtain ⟨b, hb⟩ := exists_subcube q
    rw [← hs] at hb
    have h2 : ENNReal.ofReal (u / (C ^ m * C * D ^ m)) * ENNReal.ofReal ((s / 2) ^ d) ≤
        ∫⁻ x in cube a s, (ball (0 : Space d) 1)ᶜ.indicator f x := by
      rw [← volume_cube (by positivity : 0 ≤ s / 2) b, ← setLIntegral_const]
      refine le_trans (setLIntegral_mono (hfm.indicator measurableSet_ball.compl) fun x hx ↦ ?_)
        (lintegral_mono_set fun x hx ↦ (hb hx).1)
      rw [indicator_of_mem (hb hx).2]
      refine ENNReal.ofReal_le_ofReal ?_
      have hxQ := (hb hx).1
      have hx1 : 1 ≤ ‖x‖ := by simpa using (hb hx).2
      have hxn : ‖x‖ ≤ D * s := (norm_bounds_of_mem_spaceCube hxQ).2
      obtain ⟨b1, b2⟩ := hcube q x hxQ a ha
      have c1 : φ a / C ≤ φ x := (div_le_iff₀' hC0).2 b1
      have c2 : ν a / C ≤ ν x := (div_le_iff₀' hC0).2 b2
      calc u / (C ^ m * C * D ^ m) = (φ a / C / (D * s)) ^ m * (ν a / C) := by
            simp only [u, div_pow, mul_pow]; field_simp
        _ ≤ (φ x / ‖x‖) ^ m * ν x :=
            mul_le_mul (pow_le_pow_left₀
              (div_nonneg (div_nonneg (hφ a) hC0.le) (mul_nonneg hD0.le hs0.le))
              (div_le_div₀ (hφ x) c1 (one_pos.trans_le hx1) hxn) _) c2
              (div_nonneg (hν a) hC0.le) (pow_nonneg (div_nonneg (hφ x) (norm_nonneg _)) _)
    refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul_right h2 _))
    rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hu),
      ← ENNReal.ofReal_mul (div_nonneg hu (by positivity)), ← ENNReal.ofReal_mul hK₁]
    congr 1
    simp only [K₁, div_pow]
    field_simp
    ring
  refine ⟨ENNReal.ofReal (max K₁ K₂), ENNReal.ofReal_ne_top, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left K₁ K₂)) _)
    refine (tsum_le_tsum hTlow).trans ?_
    rw [ENNReal.tsum_mul_left, ← lintegral_compl_centralCube,
      ← lintegral_indicator measurableSet_ball.compl]
    exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  · refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right K₁ K₂)) _)
    change ∫⁻ x in (ball (0 : Space d) 1)ᶜ, f x ≤ ENNReal.ofReal K₂ * ∑' q, T q
    have h1 : ∫⁻ x in (centralCube d)ᶜ, f x ≤ ENNReal.ofReal (2 ^ m) * ∑' q, T q := by
      rw [lintegral_compl_centralCube, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun q ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (isCompact_cube _ _).measurableSet fun x hx ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hxn := (norm_bounds_of_mem_spaceCube hx).1
      have h2 : φ x / ‖x‖ ≤ 2 * (φ x / 3 ^ q.1) := by
        rw [show 2 * (φ x / 3 ^ q.1) = φ x / (3 ^ q.1 / 2) by ring]
        exact div_le_div_of_nonneg_left (hφ x) (by positivity) hxn
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (hφ x) (norm_nonneg _)) h2 _) (hν x)
    -- the part of the central cube outside the ball
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℕ × {m : Fin d → Fin 3 // m ≠ 1}, q₀.1 = 0 := by
      refine ⟨(0, ⟨fun _ ↦ 0, fun e ↦ ?_⟩), rfl⟩
      have := congrFun e ⟨0, Nat.pos_of_ne_zero hd⟩
      exact zero_ne_one this
    have h2 : ∫⁻ x in (ball (0 : Space d) 1)ᶜ ∩ centralCube d, f x ≤
        ENNReal.ofReal ((C ^ 2) ^ m * C ^ 2) * T q₀ := by
      set w : ℝ := φ 0 ^ m * ν 0
      have hzero : ∀ x : Space d, ‖x‖ ≤ 3 / 2 * √d → φ x ≤ C * φ 0 ∧ φ 0 ≤ C * φ x ∧ ν x ≤ C * ν 0 ∧
          ν 0 ≤ C * ν x := by
        intro x hx
        obtain ⟨a1, a2, a3, a4⟩ := hz x hx
        exact ⟨a1.trans (mul_le_mul_of_nonneg_right hC₂C (hφ 0)),
          a2.trans (mul_le_mul_of_nonneg_right hC₂C (hφ x)),
          a3.trans (mul_le_mul_of_nonneg_right hC₂C (hν 0)),
          a4.trans (mul_le_mul_of_nonneg_right hC₂C (hν x))⟩
      have h3 : ∫⁻ x in (ball (0 : Space d) 1)ᶜ ∩ centralCube d, f x ≤
          ENNReal.ofReal (C ^ m * C * w) := by
        refine (setLIntegral_mono measurable_const (g := fun _ ↦ ENNReal.ofReal (C ^ m * C * w))
          fun x hx ↦ ENNReal.ofReal_le_ofReal ?_).trans ?_
        · have hx1 : 1 ≤ ‖x‖ := by simpa using hx.1
          have hxn : ‖x‖ ≤ √d := by
            have h0 : (0 : Space d) ∈ centralCube d := fun i ↦ by
              norm_num
            have := dist_le_of_mem_cube hx.2 h0
            rwa [dist_zero_right, mul_one] at this
          obtain ⟨a1, -, a3, -⟩ := hzero x (hxn.trans (by linarith))
          calc (φ x / ‖x‖) ^ m * ν x ≤ (C * φ 0) ^ m * (C * ν 0) :=
                mul_le_mul (pow_le_pow_left₀ (div_nonneg (hφ x) (norm_nonneg _))
                  ((div_le_self (hφ x) hx1).trans a1) _) a3 (hν x)
                  (pow_nonneg (mul_nonneg hC0.le (hφ 0)) _)
            _ = C ^ m * C * w := by simp only [w, mul_pow]; ring
        · rw [setLIntegral_const]
          refine (mul_le_mul_right (measure_mono inter_subset_right) _).trans ?_
          rw [centralCube, volume_cube zero_le_one, one_pow, ENNReal.ofReal_one, mul_one]
      have h4 : ENNReal.ofReal (w / (C ^ m * C)) ≤ T q₀ := by
        have h5 : ENNReal.ofReal (w / (C ^ m * C)) * volume (cube (spaceCorner q₀) 1) =
            ENNReal.ofReal (w / (C ^ m * C)) := by
          rw [volume_cube zero_le_one, one_pow, ENNReal.ofReal_one, mul_one]
        have e : (3 : ℝ) ^ q₀.1 = 1 := by rw [hq₀, pow_zero]
        simp only [hT, e, div_one]
        rw [← h5, ← setLIntegral_const]
        refine setLIntegral_mono' (isCompact_cube _ _).measurableSet fun x hx ↦
          ENNReal.ofReal_le_ofReal ?_
        have hxn : ‖x‖ ≤ 3 / 2 * √d := by
          have := (norm_bounds_of_mem_spaceCube (q := q₀) (x := x) (e ▸ hx)).2
          rwa [e, mul_one] at this
        have hx0 : φ 0 ≤ C * φ x ∧ ν 0 ≤ C * ν x :=
          ⟨(hzero x hxn).2.1, (hzero x hxn).2.2.2⟩
        have c1 : φ 0 / C ≤ φ x := (div_le_iff₀' hC0).2 hx0.1
        have c2 : ν 0 / C ≤ ν x := (div_le_iff₀' hC0).2 hx0.2
        calc w / (C ^ m * C) = (φ 0 / C) ^ m * (ν 0 / C) := by
              simp only [w, div_pow]; field_simp
          _ ≤ φ x ^ m * ν x :=
              mul_le_mul (pow_le_pow_left₀ (div_nonneg (hφ 0) hC0.le) c1 _) c2
                (div_nonneg (hν 0) hC0.le) (pow_nonneg (hφ x) _)
      refine h3.trans (le_trans (le_of_eq ?_) (mul_le_mul_right h4 _))
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    calc ∫⁻ x in (ball (0 : Space d) 1)ᶜ, f x
        ≤ (∫⁻ x in (ball (0 : Space d) 1)ᶜ ∩ (centralCube d)ᶜ, f x) +
            ∫⁻ x in (ball (0 : Space d) 1)ᶜ ∩ centralCube d, f x := by
          rw [add_comm, ← sdiff_eq]
          exact (lintegral_inter_add_sdiff _ _ (isCompact_cube _ _).measurableSet).ge
      _ ≤ ENNReal.ofReal (2 ^ m) * ∑' q, T q +
            ENNReal.ofReal ((C ^ 2) ^ m * C ^ 2) * ∑' q, T q :=
          add_le_add ((lintegral_mono_set inter_subset_right).trans h1)
            (h2.trans (mul_le_mul_right (le_tsum T q₀) _))
      _ = ENNReal.ofReal K₂ * ∑' q, T q := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **(23)**: `𝔼 [W(A_𝒫, ∞)] ∼ ∫_{ℝᵈ \ 𝔹} (φ(x) / |x|)^(d-2) ν(x) dx`. -/
theorem AdmissibleInSpace.lintegral_wienerSeries (hd : 3 ≤ d) (h : AdmissibleInSpace φ ν) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      (N : Ω → Measure (Space d)), IsPoissonProcess P N (intensity univ ν) →
        ∫⁻ ω, wienerSeriesAtInfinity (archipelago univ φ (N ω)) ∂P ≤
            C * ∫⁻ x in (ball 0 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ (d - 2) * ν x) ∧
          ∫⁻ x in (ball 0 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ (d - 2) * ν x) ≤
            C * ∫⁻ ω, wienerSeriesAtInfinity (archipelago univ φ (N ω)) ∂P := by
  obtain ⟨C₁, -, h22⟩ := h.lintegral_capacity.{u} hd
  obtain ⟨K, hK, hsum⟩ := exists_tsum_comparable h (by omega : d ≠ 0) (d - 2)
  obtain ⟨C₀, hC₀, hcmp⟩ := h.exists_comparable_hatSet
  set C₂ : ℝ := max C₀ 1
  set A : ℝ≥0∞ := C₁ * ENNReal.ofReal (C₂ ^ (d - 2)) * K
  have hA : A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hK
  refine ⟨A.toNNReal + 1, add_pos_of_nonneg_of_pos zero_le one_pos, fun P N hN ↦ ?_⟩
  have hAC : A ≤ ((A.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hA]
    exact le_self_add
  set I := ∫⁻ x in (ball (0 : Space d) 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ (d - 2) * ν x)
  set T : ℕ × {m : Fin d → Fin 3 // m ≠ 1} → ℝ≥0∞ := fun q ↦
    ∫⁻ x in cube (spaceCorner q) (3 ^ q.1), ENNReal.ofReal ((φ x / 3 ^ q.1) ^ (d - 2) * ν x)
  set E : ℕ × {m : Fin d → Fin 3 // m ≠ 1} → ℝ≥0∞ := fun q ↦
    ∫⁻ ω, capacity (archipelago univ φ (N ω) ∩ cube (spaceCorner q) (3 ^ q.1)) ∂P
  set w : ℕ × {m : Fin d → Fin 3 // m ≠ 1} → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal ((((3 : ℝ) ^ q.1) ^ (d - 2))⁻¹)
  have hW : ∫⁻ ω, wienerSeriesAtInfinity (archipelago univ φ (N ω)) ∂P = ∑' q, w q * E q := by
    unfold wienerSeriesAtInfinity
    rw [lintegral_tsum fun q ↦
      (h.aemeasurable_capacity hN (isCompact_cube _ _)).const_mul _]
    exact tsum_congr fun q ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have key : ∀ q, w q * E q ≤ C₁ * ENNReal.ofReal (C₂ ^ (d - 2)) * T q ∧
      T q ≤ C₁ * ENNReal.ofReal (C₂ ^ (d - 2)) * (w q * E q) := by
    intro q
    set s : ℝ := 3 ^ q.1 with hs
    have hs0 : 0 < s := by positivity
    set a := spaceCorner q
    have ha : a ∈ cube a s := fun i ↦ ⟨le_rfl, le_add_of_nonneg_right hs0.le⟩
    obtain ⟨h1, h2⟩ := h22 P N hN q a (hs ▸ ha)
    rw [← hs] at h1 h2
    have hQm := (isCompact_cube a s).measurableSet
    set Λ := intensity univ ν (cube a s) with hΛdef
    have hΛ : Λ = ∫⁻ x in cube a s, ENNReal.ofReal (ν x) := by
      rw [hΛdef, intensity, Measure.restrict_univ, withDensity_apply _ hQm]
    have hcube : ∀ x ∈ cube a s, φ x ≤ C₂ * φ a ∧ φ a ≤ C₂ * φ x := by
      intro x hx
      obtain ⟨b1, b2, -, -, -⟩ := hcmp q a ha x (Or.inr hx)
      have hle : C₀ ≤ C₂ := le_max_left _ _
      exact ⟨b1.trans (mul_le_mul_of_nonneg_right hle (h.radius_pos a).le),
        b2.trans (mul_le_mul_of_nonneg_right hle (h.radius_pos x).le)⟩
    have hws : w q = ENNReal.ofReal ((s ^ (d - 2))⁻¹) := rfl
    have hint : ∀ c : ℝ, 0 ≤ c → ∫⁻ x in cube a s, ENNReal.ofReal (c * ν x) =
        ENNReal.ofReal c * Λ := by
      intro c hc
      rw [hΛ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [ENNReal.ofReal_mul hc]
    have hφa := (h.radius_pos a).le
    have e1 : w q * (ENNReal.ofReal (φ a ^ (d - 2)) * Λ) =
        ∫⁻ x in cube a s, ENNReal.ofReal ((φ a / s) ^ (d - 2) * ν x) := by
      rw [hint _ (by positivity), hws, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        div_pow, inv_mul_eq_div]
    have hcmpint : ∀ f g : Space d → ℝ, (∀ x ∈ cube a s, 0 ≤ f x) →
        (∀ x ∈ cube a s, f x ≤ C₂ * g x) →
        ∫⁻ x in cube a s, ENNReal.ofReal ((f x / s) ^ (d - 2) * ν x) ≤
          ENNReal.ofReal (C₂ ^ (d - 2)) *
            ∫⁻ x in cube a s, ENNReal.ofReal ((g x / s) ^ (d - 2) * ν x) := by
      intro f g hf hfg
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hQm fun x hx ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_pow, ← mul_div_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (hf x hx) hs0.le)
          (div_le_div_of_nonneg_right (hfg x hx) hs0.le) _) (h.intensity_nonneg x))
    have hTq : T q = ∫⁻ x in cube a s, ENNReal.ofReal ((φ x / s) ^ (d - 2) * ν x) := rfl
    constructor
    · calc w q * E q ≤ w q * (C₁ * (ENNReal.ofReal (φ a ^ (d - 2)) * Λ)) :=
            mul_le_mul_right h1 _
        _ = C₁ * (w q * (ENNReal.ofReal (φ a ^ (d - 2)) * Λ)) := mul_left_comm _ _ _
        _ ≤ C₁ * (ENNReal.ofReal (C₂ ^ (d - 2)) * T q) := by
            rw [e1, hTq]
            exact mul_le_mul_right (hcmpint (fun _ ↦ φ a) φ (fun _ _ ↦ hφa)
              fun x hx ↦ (hcube x hx).2) _
        _ = _ := (mul_assoc _ _ _).symm
    · calc T q ≤ ENNReal.ofReal (C₂ ^ (d - 2)) *
            (w q * (ENNReal.ofReal (φ a ^ (d - 2)) * Λ)) := by
            rw [e1, hTq]
            exact hcmpint φ (fun _ ↦ φ a) (fun x _ ↦ (h.radius_pos x).le)
              fun x hx ↦ (hcube x hx).1
        _ ≤ ENNReal.ofReal (C₂ ^ (d - 2)) * (w q * (C₁ * E q)) :=
            mul_le_mul_right (mul_le_mul_right h2 _) _
        _ = _ := by ring
  rw [hW]
  constructor
  · refine le_trans ?_ (mul_le_mul_left hAC _)
    calc ∑' q, w q * E q ≤ ∑' q, C₁ * ENNReal.ofReal (C₂ ^ (d - 2)) * T q :=
          tsum_le_tsum fun q ↦ (key q).1
      _ = C₁ * ENNReal.ofReal (C₂ ^ (d - 2)) * ∑' q, T q := ENNReal.tsum_mul_left
      _ ≤ C₁ * ENNReal.ofReal (C₂ ^ (d - 2)) * (K * I) := mul_le_mul_right hsum.1 _
      _ = A * I := (mul_assoc _ _ _).symm
  · refine le_trans ?_ (mul_le_mul_left hAC _)
    calc I ≤ K * ∑' q, T q := hsum.2
      _ ≤ K * ∑' q, C₁ * ENNReal.ofReal (C₂ ^ (d - 2)) * (w q * E q) :=
          mul_le_mul_right (tsum_le_tsum fun q ↦ (key q).2) _
      _ = A * ∑' q, w q * E q := by
          rw [ENNReal.tsum_mul_left, ← mul_assoc]
          congr 1
          exact mul_comm _ _

/-- **The criterion of Section 5.** Percolation diffusion occurs in space if and only if the
integral in (23) is finite, and then the archipelago is avoidable with probability `1`. -/
theorem percolation_in_space (hd : 3 ≤ d) (h : AdmissibleInSpace φ ν) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Space d)}
    (hN : IsPoissonProcess P N (intensity univ ν)) :
    (P {ω | AvoidableInSpace (archipelago univ φ (N ω))} ≠ 0 ↔
        ∫⁻ x in (ball (0 : Space d) 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ (d - 2) * ν x) ≠ ∞) ∧
      (P {ω | AvoidableInSpace (archipelago univ φ (N ω))} ≠ 0 →
        ∀ᵐ ω ∂P, AvoidableInSpace (archipelago univ φ (N ω))) := by
  have := hN.isProbabilityMeasure
  have := sigmaFinite_intensity (univ : Set (Space d)) ν
  have hd0 : d ≠ 0 := by omega
  obtain ⟨C, -, h23⟩ := h.lintegral_wienerSeries hd
  obtain ⟨h23a, h23b⟩ := h23 P N hN
  set I := ∫⁻ x in (ball (0 : Space d) 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ (d - 2) * ν x)
  set S := {ω | AvoidableInSpace (archipelago univ φ (N ω))}
  have hfin : ∀ K ⊆ (univ : Set (Space d)), IsCompact K → intensity univ ν K < ∞ :=
    fun K _ hK ↦ h.intensity_lt_top hK
  -- the cubes, indexed by the natural numbers
  have : Nonempty {m : Fin d → Fin 3 // m ≠ 1} := by
    refine ⟨⟨fun _ ↦ 0, fun e ↦ ?_⟩⟩
    exact zero_ne_one (congrFun e ⟨0, Nat.pos_of_ne_zero hd0⟩)
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ × {m : Fin d → Fin 3 // m ≠ 1}) := nonempty_equiv_of_countable
  set Q : ℕ → Set (Space d) := fun k ↦ cube (spaceCorner (e k)) (3 ^ (e k).1)
  set w : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((((3 : ℝ) ^ (e k).1) ^ (d - 2))⁻¹)
  have hQ : ∀ k, IsCompact (Q k) := fun k ↦ isCompact_cube _ _
  have hK : ∀ k, ∃ K ⊆ (univ : Set (Space d)), IsCompact K ∧ hatSet univ φ (Q k) ⊆ K := by
    intro k
    obtain ⟨K, hK, hsub⟩ := h.exists_hatSet_subset (hQ k)
    exact ⟨K, subset_univ _, hK, hsub⟩
  obtain ⟨n, hn⟩ := h.exists_encard_hatSet_le
  have hn' : ∀ k, {j | (hatSet univ φ (Q j) ∩ hatSet univ φ (Q k)).Nonempty}.encard ≤ n := by
    intro k
    refine le_trans ?_ (hn (e k))
    rw [← e.injective.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨j, hj, rfl⟩
    exact hj
  have hw : ∀ k, w k * capacity (Q k) ≤ ((√d).toNNReal ^ (d - 2) : ℝ≥0) := by
    intro k
    set s : ℝ := 3 ^ (e k).1
    have hs0 : 0 < s := by positivity
    have hsub : Q k ⊆ closedBall (spaceCorner (e k)) (√d * s) := fun x hx ↦
      dist_le_of_mem_cube hx fun i ↦ ⟨le_rfl, le_add_of_nonneg_right hs0.le⟩
    have h1 := (capacity_mono hsub).trans_eq (capacity_closedBall hd (by positivity) _)
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    change ENNReal.ofReal ((s ^ (d - 2))⁻¹) * _ = _
    rw [← ENNReal.ofReal_mul (by positivity), mul_pow, mul_comm (√(d : ℝ) ^ _),
      inv_mul_cancel_left₀ (pow_ne_zero _ hs0.ne'), ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ENNReal.coe_pow]
    rfl
  obtain ⟨h01, hiff⟩ := tsum_mul_capacity_zero_one isOpen_univ h.measurable_radius hN hfin hQ hK
    hn' hw
  have hWs : ∀ ω, ∑' k, w k * capacity (archipelago univ φ (N ω) ∩ Q k) =
      wienerSeriesAtInfinity (archipelago univ φ (N ω)) := fun ω ↦
    e.tsum_eq fun q ↦ ENNReal.ofReal ((((3 : ℝ) ^ q.1) ^ (d - 2))⁻¹) *
      capacity (archipelago univ φ (N ω) ∩ cube (spaceCorner q) (3 ^ q.1))
  simp only [hWs] at h01 hiff
  set S' := {ω | wienerSeriesAtInfinity (archipelago univ φ (N ω)) ≠ ∞}
  have hae : S =ᵐ[P] S' := by
    filter_upwards [hN.ae_isRegularIn isOpen_univ hfin] with ω hω
    exact avoidableInSpace_iff hd (h.isClosed_archipelago hω)
  have hWm : AEMeasurable (fun ω ↦ wienerSeriesAtInfinity (archipelago univ φ (N ω))) P := by
    unfold wienerSeriesAtInfinity
    exact AEMeasurable.tsum fun q ↦
      (h.aemeasurable_capacity hN (isCompact_cube _ _)).const_mul _
  have hS'm : NullMeasurableSet S' P :=
    (hWm.nullMeasurable (measurableSet_singleton ∞)).compl
  have hS : P S = P S' := measure_congr hae
  have hae1 : P S' = 1 → ∀ᵐ ω ∂P, ω ∈ S' := fun h1 ↦
    mem_ae_iff.2 ((prob_compl_eq_zero_iff₀ hS'm).2 h1)
  have hmain : P S ≠ 0 → ∀ᵐ ω ∂P, ω ∈ S' := fun h0 ↦
    hae1 (h01.resolve_left (hS ▸ h0))
  have hI : P S ≠ 0 ↔ I ≠ ∞ := by
    constructor
    · intro h0
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hiff.2 (hmain h0))) h23b
    · intro hI
      have h1 := hiff.1 (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hI) h23a)
      have h2 : P S' = 1 := by
        rw [← prob_compl_eq_zero_iff₀ hS'm]
        exact h1
      rw [hS, h2]
      exact one_ne_zero
  refine ⟨hI, fun h0 ↦ ?_⟩
  filter_upwards [hmain h0, hae] with ω h1 h2
  exact h2.mpr h1

/-- The last remark of the paper: for `ν` constant and `φ` radial the criterion is
`∫₁^∞ r φ(r)^(d-2) dr < ∞`. -/
theorem percolation_in_space_radial (hd : 3 ≤ d) {φ₀ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : AdmissibleInSpace (fun x : Space d ↦ φ₀ ‖x‖) fun _ ↦ c) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Space d)}
    (hN : IsPoissonProcess P N (intensity univ fun _ ↦ c)) :
    P {ω | AvoidableInSpace (archipelago univ (fun x ↦ φ₀ ‖x‖) (N ω))} ≠ 0 ↔
      ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r * φ₀ r ^ (d - 2)) ≠ ∞ := by
  rw [(percolation_in_space hd h hN).1]
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  -- a measurable function which agrees with `φ₀` on the positive half-line
  set e : Space d := EuclideanSpace.single ⟨0, by omega⟩ 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  set ψ : ℝ → ℝ := fun t ↦ φ₀ ‖t • e‖
  have hψm : Measurable ψ := h.measurable_radius.comp (measurable_id.smul_const e)
  have hψ : ∀ t, 0 ≤ t → ψ t = φ₀ t := fun t ht ↦ by
    simp only [ψ, norm_smul, hen, mul_one, Real.norm_of_nonneg ht]
  set f : ℝ → ℝ≥0∞ := (Ici 1).indicator fun r ↦ ENNReal.ofReal ((ψ r / r) ^ (d - 2) * c)
  have hf : Measurable f :=
    ((((hψm.div measurable_id).pow_const _).mul_const c).ennreal_ofReal).indicator
      measurableSet_Ici
  have h1 : ∫⁻ x in (ball (0 : Space d) 1)ᶜ, ENNReal.ofReal ((φ₀ ‖x‖ / ‖x‖) ^ (d - 2) * c) =
      ∫⁻ x : Space d, f ‖x‖ := by
    rw [← lintegral_indicator measurableSet_ball.compl]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 1 ≤ ‖x‖
    · have hx' : x ∈ (ball (0 : Space d) 1)ᶜ := by simpa using hx
      rw [indicator_of_mem hx']
      simp only [f, indicator_of_mem (show ‖x‖ ∈ Ici (1 : ℝ) from hx), hψ _ (norm_nonneg x)]
    · have hx' : x ∉ (ball (0 : Space d) 1)ᶜ := by simpa using hx
      rw [indicator_of_notMem hx']
      exact (indicator_of_notMem (show ‖x‖ ∉ Ici (1 : ℝ) from hx) _).symm
  have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * f r =
      ENNReal.ofReal c * ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r * φ₀ r ^ (d - 2)) := by
    have e1 : (fun r ↦ ENNReal.ofReal (r ^ (d - 1)) * f r) = (Ici 1).indicator
        fun r ↦ ENNReal.ofReal (r ^ (d - 1)) * ENNReal.ofReal ((ψ r / r) ^ (d - 2) * c) := by
      funext r
      exact (indicator_mul_right (Ici (1 : ℝ)) (fun r : ℝ ↦ ENNReal.ofReal (r ^ (d - 1)))
        fun r ↦ ENNReal.ofReal ((ψ r / r) ^ (d - 2) * c)).symm
    have e2 : Ici (1 : ℝ) ∩ Ioi 0 = Ici 1 :=
      inter_eq_left.2 fun r hr ↦ lt_of_lt_of_le one_pos (mem_Ici.1 hr)
    rw [e1, setLIntegral_indicator measurableSet_Ici, e2, setLIntegral_congr Ioi_ae_eq_Ici.symm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := one_pos.trans hr
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc.le, hψ r hr0.le]
    congr 1
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ, div_pow]
    field_simp
  rw [h1, TauCeti.lintegral_fun_norm_addHaar (μ := (volume : Measure (Space d))) hf,
    finrank_euclideanSpace_fin, h2]
  have hA : (d : ℝ≥0∞) * volume (ball (0 : Space d) 1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (by omega : d ≠ 0))
      (measure_ball_pos volume (0 : Space d) one_pos).ne'
  have hAt : (d : ℝ≥0∞) * volume (ball (0 : Space d) 1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) measure_ball_lt_top.ne
  have hc0 : ENNReal.ofReal c ≠ 0 := by simpa using hc
  rw [← mul_assoc]
  refine not_congr ⟨fun htop ↦ ?_, fun htop ↦ ?_⟩
  · exact (ENNReal.mul_eq_top.1 htop).elim And.right fun h ↦
      absurd h.1 (ENNReal.mul_ne_top hAt ENNReal.ofReal_ne_top)
  · rw [htop, ENNReal.mul_top (mul_ne_zero hA hc0)]

end PD
