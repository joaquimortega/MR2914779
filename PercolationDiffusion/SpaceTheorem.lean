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

Section 5 of the paper, for `d ≥ 3` and assumptions `AdmissibleInSpace φ ν` on the obstacles:

* `AdmissibleInSpace.lintegral_capacity` is the estimate (22) of the expected capacity of the
  obstacles in a cube;
* `AdmissibleInSpace.lintegral_wienerSeries` is the estimate (23) of the expected value of the
  Wiener series, obtained from (22) by summation over the cubes;
* `percolation_in_space` is the criterion for percolation diffusion: by the Wiener criterion at
  infinity and the zero-one law for the series, it is the finiteness of the integral in (23);
* `percolation_in_space_radial` is the radial case, by polar coordinates.

Blueprint: `blueprint/M11_Space.md`, Part B.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

universe u

variable {d : ℕ} {φ ν : Space d → ℝ}

/-- The mass of a set `H` near `x` is at most a multiple of the mass of a cube of side `s`, for a
density which is comparable with its value at `x` on the set and on the cube. -/
private theorem withDensity_le_mul_withDensity_cube (hν : Measurable ν) {C s : ℝ} (hC : 0 < C)
    (hs : 0 ≤ s) {x a : Space d} (hνx : 0 ≤ ν x) {H : Set (Space d)} (hH : MeasurableSet H)
    (hHx : H ⊆ closedBall x (C * s)) (hHν : ∀ p ∈ H, ν p ≤ C * ν x)
    (hQν : ∀ p ∈ cube a s, ν x ≤ C * ν p) :
    volume.withDensity (fun y ↦ ENNReal.ofReal (ν y)) H ≤
      ENNReal.ofReal (C ^ 2 * C ^ d) * volume (closedBall (0 : Space d) 1) *
        volume.withDensity (fun y ↦ ENNReal.ofReal (ν y)) (cube a s) := by
  have h3 : volume.withDensity (fun y ↦ ENNReal.ofReal (ν y)) H ≤
      ENNReal.ofReal (C * ν x) * volume (closedBall x (C * s)) := by
    rw [withDensity_apply _ hH, ← setLIntegral_const]
    exact (setLIntegral_mono measurable_const fun p hp ↦
      ENNReal.ofReal_le_ofReal (hHν p hp)).trans (lintegral_mono_set hHx)
  have h4 : ENNReal.ofReal (ν x / C) * ENNReal.ofReal (s ^ d) ≤
      volume.withDensity (fun y ↦ ENNReal.ofReal (ν y)) (cube a s) := by
    rw [← volume_cube hs a, withDensity_apply _ (isCompact_cube _ _).measurableSet,
      ← setLIntegral_const]
    refine setLIntegral_mono hν.ennreal_ofReal fun p hp ↦ ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀' hC]
    exact hQν p hp
  refine h3.trans (le_trans (le_of_eq ?_) (mul_le_mul_right h4 _))
  rw [Measure.addHaar_closedBall' volume x (by positivity), finrank_euclideanSpace_fin,
    mul_right_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [mul_pow]
  field_simp

/-- The upper bound in (22), for a cube on which and around which `φ` and `ν` are comparable with
their values at `x`. -/
private theorem lintegral_capacity_cube_le (hd : 3 ≤ d) (h : AdmissibleInSpace φ ν)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Space d)}
    (hN : IsPoissonProcess P N (intensity univ ν)) (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1})
    {C : ℝ} (hC : 0 < C) {x : Space d}
    (hcmp : ∀ p ∈ hatSet univ φ (cube (spaceCorner q) (3 ^ q.1)) ∪
        cube (spaceCorner q) (3 ^ q.1),
      φ p ≤ C * φ x ∧ φ x ≤ C * φ p ∧ ν p ≤ C * ν x ∧ ν x ≤ C * ν p ∧
        dist p x ≤ C * 3 ^ q.1) :
    ∫⁻ ω, capacity (archipelago univ φ (N ω) ∩ cube (spaceCorner q) (3 ^ q.1)) ∂P ≤
      ENNReal.ofReal (C ^ (d - 2)) *
          (ENNReal.ofReal (C ^ 2 * C ^ d) * volume (closedBall (0 : Space d) 1)) *
        (ENNReal.ofReal (φ x ^ (d - 2)) * intensity univ ν (cube (spaceCorner q) (3 ^ q.1))) := by
  have := sigmaFinite_intensity (univ : Set (Space d)) ν
  set Q := cube (spaceCorner q) (3 ^ q.1)
  have hQc : IsCompact Q := isCompact_cube _ _
  obtain ⟨K, hK, hsub⟩ := h.exists_hatSet_subset hQc
  have hm := measurableSet_hatSet MeasurableSet.univ h.measurable_radius hQc
  refine (lintegral_capacity_le hd isOpen_univ h.measurable_radius
    (fun p _ ↦ (h.radius_pos p).le) hN (fun K _ hK ↦ h.intensity_lt_top hK) hQc hK
    (subset_univ _) hsub).trans ?_
  have h1 : ∫⁻ p in hatSet univ φ Q, ENNReal.ofReal (φ p ^ (d - 2)) ∂intensity univ ν ≤
      ENNReal.ofReal ((C * φ x) ^ (d - 2)) * intensity univ ν (hatSet univ φ Q) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun p hp ↦ ENNReal.ofReal_le_ofReal ?_
    exact pow_le_pow_left₀ (h.radius_pos p).le (hcmp p (Or.inl hp)).1 _
  have h2 : intensity univ ν (hatSet univ φ Q) ≤
      ENNReal.ofReal (C ^ 2 * C ^ d) * volume (closedBall (0 : Space d) 1) *
        intensity univ ν Q := by
    rw [intensity, Measure.restrict_univ]
    exact withDensity_le_mul_withDensity_cube h.measurable_intensity hC (by positivity)
      (h.intensity_nonneg x) hm (fun p hp ↦ (hcmp p (Or.inl hp)).2.2.2.2)
      (fun p hp ↦ (hcmp p (Or.inl hp)).2.2.1) fun p hp ↦ (hcmp p (Or.inr hp)).2.2.2.1
  refine h1.trans ((mul_le_mul_right h2 _).trans (le_of_eq ?_))
  rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hC.le _)]
  ring

/-- The lower bound in (22), for a cube on which `φ` and `ν` are comparable with their values at
`x`. -/
private theorem exists_le_lintegral_capacity_cube (hd : 3 ≤ d) (h : AdmissibleInSpace φ ν)
    {C M : ℝ} (hC₁ : 1 ≤ C) (hM : 0 < M)
    (hMb : ∀ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}, ∀ x ∈ cube (spaceCorner q) (3 ^ q.1),
      ((3 : ℝ) ^ q.1) ^ 2 * φ x ^ (d - 2) * ν x ≤ M) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      (N : Ω → Measure (Space d)), IsPoissonProcess P N (intensity univ ν) →
      ∀ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}, ∀ x ∈ cube (spaceCorner q) (3 ^ q.1),
      (∀ p ∈ cube (spaceCorner q) (3 ^ q.1),
        φ p ≤ C * φ x ∧ φ x ≤ C * φ p ∧ ν p ≤ C * ν x ∧ ν x ≤ C * ν p) →
      ENNReal.ofReal (φ x ^ (d - 2)) * intensity univ ν (cube (spaceCorner q) (3 ^ q.1)) ≤
        L * ∫⁻ ω, capacity (archipelago univ φ (N ω) ∩ cube (spaceCorner q) (3 ^ q.1)) ∂P := by
  obtain ⟨c, b, hc0, -, hb, hr⟩ := h.exists_radius_le
  have hC0 : 0 < C := one_pos.trans_le hC₁
  set B : ℝ := 3 / 2 * √d * c + b + 1
  have hB : 0 < B := by positivity
  obtain ⟨cl, hcl, hlow⟩ := exists_mul_le_lintegral_capacity.{u} hd B (C ^ 2) M hB
    (pow_pos hC0 _) hM
  have hcl0 : (cl : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hcl.ne'
  refine ⟨ENNReal.ofReal (C ^ (d - 2)) * (cl : ℝ≥0∞)⁻¹,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hcl0),
    fun P N hN q x hx hcmp' ↦ ?_⟩
  have hfin : ∀ K ⊆ (univ : Set (Space d)), IsCompact K → intensity univ ν K < ∞ :=
    fun K _ hK ↦ h.intensity_lt_top hK
  set Q := cube (spaceCorner q) (3 ^ q.1) with hQ
  set s : ℝ := 3 ^ q.1
  have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hs0 : 0 < s := by positivity
  have hφ := (h.radius_pos x).le
  have hν := h.intensity_nonneg x
  -- the assumptions of the lower bound for one cube
  have hbound : φ x / C ≤ B * s := by
    have h2 := (norm_bounds_of_mem_spaceCube hx).2
    change ‖x‖ ≤ 3 / 2 * √d * s at h2
    refine (div_le_self hφ hC₁).trans ((hr x).trans ?_)
    have h3 : c * ‖x‖ ≤ c * (3 / 2 * √d * s) := mul_le_mul_of_nonneg_left h2 hc0
    have h4 : b ≤ b * s := le_mul_of_one_le_right hb hs1
    simp only [B]
    linear_combination h3 + h4 + hs0.le
  have hsmall : s ^ 2 * (φ x / C) ^ (d - 2) * (ν x / C) ≤ M := by
    refine le_trans ?_ (hMb q x hx)
    change s ^ 2 * (φ x / C) ^ (d - 2) * (ν x / C) ≤ s ^ 2 * φ x ^ (d - 2) * ν x
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hφ hC0.le) (div_le_self hφ hC₁) _) (sq_nonneg _))
      (div_le_self hν hC₁) (div_nonneg hν hC0.le)
      (mul_nonneg (sq_nonneg _) (pow_nonneg hφ _))
  have hφQ : ∀ p ∈ Q, φ x / C ≤ φ p := fun p hp ↦ by
    rw [div_le_iff₀' hC0]
    exact (hcmp' p hp).2.1
  have hνQ : ∀ p ∈ Q, ν x / C ≤ ν p := fun p hp ↦ by
    rw [div_le_iff₀' hC0]
    exact (hcmp' p hp).2.2.2
  have hνQ' : ∀ p ∈ Q, ν p ≤ C ^ 2 * (ν x / C) := fun p hp ↦ by
    refine (hcmp' p hp).2.2.1.trans_eq ?_
    field_simp
  have h1 := hlow univ φ ν (spaceCorner q) s (φ x / C) (ν x / C) isOpen_univ hfin hs0
    (subset_univ _) (div_pos (h.radius_pos x) hC0) (div_nonneg hν hC0.le) hbound hsmall
    hφQ hνQ hνQ' P N hN
  rw [← hQ] at h1
  have e : ENNReal.ofReal (φ x ^ (d - 2)) =
      ENNReal.ofReal (C ^ (d - 2)) * ENNReal.ofReal ((φ x / C) ^ (d - 2)) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hC0.le _), ← mul_pow, mul_div_cancel₀ _ hC0.ne']
  refine le_of_eq_of_le ?_ (mul_le_mul_right h1 _)
  rw [e, mul_assoc (cl : ℝ≥0∞), mul_assoc (ENNReal.ofReal _) (cl : ℝ≥0∞)⁻¹,
    ← mul_assoc (cl : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hcl0 ENNReal.coe_ne_top, one_mul,
    mul_assoc]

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
  obtain ⟨C, hC, hcmp⟩ := h.exists_one_le_comparable_hatSet
  have hC0 : 0 < C := one_pos.trans_le hC
  obtain ⟨M, hM, hMb⟩ := h.exists_mul_le
  obtain ⟨L, hL, hlow⟩ := exists_le_lintegral_capacity_cube.{u} hd h hC hM hMb
  set U : ℝ≥0∞ := ENNReal.ofReal (C ^ (d - 2)) *
    (ENNReal.ofReal (C ^ 2 * C ^ d) * volume (closedBall (0 : Space d) 1))
  have hU : U ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)
  have hUL : U + L ≠ ∞ := ENNReal.add_ne_top.2 ⟨hU, hL⟩
  refine ⟨(U + L).toNNReal + 1, add_pos_of_nonneg_of_pos zero_le one_pos,
    fun P N hN q x hx ↦ ?_⟩
  have hUC : U ≤ ((U + L).toNNReal + 1 : ℝ≥0) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hUL]
    exact le_add_right le_self_add
  have hLC : L ≤ ((U + L).toNNReal + 1 : ℝ≥0) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hUL]
    exact le_add_right le_add_self
  refine ⟨(lintegral_capacity_cube_le hd h hN q hC0 (hcmp q x hx)).trans
    (mul_le_mul_left hUC _), (hlow P N hN q x hx fun p hp ↦ ?_).trans (mul_le_mul_left hLC _)⟩
  obtain ⟨a1, a2, a3, a4, -⟩ := hcmp q x hx p (Or.inr hp)
  exact ⟨a1, a2, a3, a4⟩

/-- A cube of Section 5 contains a cube of half the side outside the unit ball. -/
private theorem exists_subcube (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}) :
    ∃ b : Space d, cube b (3 ^ q.1 / 2) ⊆ cube (spaceCorner q) (3 ^ q.1) ∩ (ball 0 1)ᶜ := by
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

/-- The part of one cube of the sum in (23) is bounded by the integral of (23) over the part of
the cube outside the unit ball, for functions whose values on the cube are comparable. -/
private theorem setLIntegral_cube_le_compl_ball (hd : d ≠ 0) (hφ : ∀ x, 0 ≤ φ x)
    (hν : ∀ x, 0 ≤ ν x) (hφm : Measurable φ) (hνm : Measurable ν) (m : ℕ) {C : ℝ} (hC0 : 0 < C)
    (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1})
    (hcube : ∀ x ∈ cube (spaceCorner q) (3 ^ q.1), ∀ y ∈ cube (spaceCorner q) (3 ^ q.1),
      φ y ≤ C * φ x ∧ ν y ≤ C * ν x) :
    ∫⁻ x in cube (spaceCorner q) (3 ^ q.1), ENNReal.ofReal ((φ x / 3 ^ q.1) ^ m * ν x) ≤
      ENNReal.ofReal (2 ^ d * (C ^ 2) ^ m * C ^ 2 * (3 / 2 * √d) ^ m) *
        ∫⁻ x in cube (spaceCorner q) (3 ^ q.1), (ball (0 : Space d) 1)ᶜ.indicator
          (fun x ↦ ENNReal.ofReal ((φ x / ‖x‖) ^ m * ν x)) x := by
  set D : ℝ := 3 / 2 * √d
  have hD0 : 0 < D := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    positivity
  set f : Space d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((φ x / ‖x‖) ^ m * ν x)
  have hfm : Measurable f :=
    (((hφm.div measurable_norm).pow_const _).mul hνm).ennreal_ofReal
  set K₁ : ℝ := 2 ^ d * (C ^ 2) ^ m * C ^ 2 * D ^ m with hK₁def
  have hK₁ : 0 ≤ K₁ := by positivity
  set s : ℝ := 3 ^ q.1 with hs
  have hs0 : 0 < s := by positivity
  set a := spaceCorner q
  have ha : a ∈ cube a s := corner_mem_cube a hs0.le
  set u : ℝ := (φ a / s) ^ m * ν a
  have hu : 0 ≤ u :=
    mul_nonneg (pow_nonneg (div_nonneg (hφ a) hs0.le) _) (hν a)
  have h1 : ∫⁻ x in cube a s, ENNReal.ofReal ((φ x / s) ^ m * ν x) ≤
      ENNReal.ofReal (C ^ m * C * u) * ENNReal.ofReal (s ^ d) := by
    rw [← volume_cube hs0.le a, ← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨b1, b2⟩ := hcube a ha x hx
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
    obtain ⟨b1, b2⟩ := hcube x hxQ a ha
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
  simp only [hK₁def, div_pow]
  field_simp
  ring

/-- The integral of (23) over the complement of the central cube is bounded by the sum over the
cubes. -/
private theorem setLIntegral_compl_centralCube_le_tsum (hφ : ∀ x, 0 ≤ φ x) (hν : ∀ x, 0 ≤ ν x)
    (m : ℕ) :
    ∫⁻ x in (centralCube d)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ m * ν x) ≤
      ENNReal.ofReal (2 ^ m) * ∑' q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
        ∫⁻ x in cube (spaceCorner q) (3 ^ q.1), ENNReal.ofReal ((φ x / 3 ^ q.1) ^ m * ν x) := by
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

/-- The integral of (23) over the part of the central cube outside the unit ball is bounded by the
term of a cube of side `1`. -/
private theorem setLIntegral_centralCube_le (hd : d ≠ 0) (hφ : ∀ x, 0 ≤ φ x) (hν : ∀ x, 0 ≤ ν x)
    (m : ℕ) {C : ℝ} (hC0 : 0 < C)
    (hzero : ∀ x : Space d, ‖x‖ ≤ 3 / 2 * √d →
      φ x ≤ C * φ 0 ∧ φ 0 ≤ C * φ x ∧ ν x ≤ C * ν 0 ∧ ν 0 ≤ C * ν x)
    {q₀ : ℕ × {m : Fin d → Fin 3 // m ≠ 1}} (hq₀ : q₀.1 = 0) :
    ∫⁻ x in (ball (0 : Space d) 1)ᶜ ∩ centralCube d, ENNReal.ofReal ((φ x / ‖x‖) ^ m * ν x) ≤
      ENNReal.ofReal ((C ^ 2) ^ m * C ^ 2) *
        ∫⁻ x in cube (spaceCorner q₀) (3 ^ q₀.1), ENNReal.ofReal ((φ x / 3 ^ q₀.1) ^ m * ν x) := by
  have hsd : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd)
  set f : Space d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((φ x / ‖x‖) ^ m * ν x)
  set w : ℝ := φ 0 ^ m * ν 0 with hw
  have e : (3 : ℝ) ^ q₀.1 = 1 := by rw [hq₀, pow_zero]
  rw [e]
  simp only [div_one]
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
        _ = C ^ m * C * w := by simp only [hw, mul_pow]; ring
    · rw [setLIntegral_const]
      refine (mul_le_mul_right (measure_mono inter_subset_right) _).trans ?_
      rw [centralCube, volume_cube zero_le_one, one_pow, ENNReal.ofReal_one, mul_one]
  have h4 : ENNReal.ofReal (w / (C ^ m * C)) ≤
      ∫⁻ x in cube (spaceCorner q₀) 1, ENNReal.ofReal (φ x ^ m * ν x) := by
    have h5 : ENNReal.ofReal (w / (C ^ m * C)) * volume (cube (spaceCorner q₀) 1) =
        ENNReal.ofReal (w / (C ^ m * C)) := by
      rw [volume_cube zero_le_one, one_pow, ENNReal.ofReal_one, mul_one]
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
          simp only [hw, div_pow]; field_simp
      _ ≤ φ x ^ m * ν x :=
          mul_le_mul (pow_le_pow_left₀ (div_nonneg (hφ 0) hC0.le) c1 _) c2
            (div_nonneg (hν 0) hC0.le) (pow_nonneg (hφ x) _)
  refine h3.trans (le_trans (le_of_eq ?_) (mul_le_mul_right h4 _))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- The comparison of the sum over the cubes with the integral of (23). -/
private theorem exists_tsum_comparable (h : AdmissibleInSpace φ ν) (hd : d ≠ 0) (m : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      (∑' q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}, ∫⁻ x in cube (spaceCorner q) (3 ^ q.1),
          ENNReal.ofReal ((φ x / 3 ^ q.1) ^ m * ν x)) ≤
        K * ∫⁻ x in (ball (0 : Space d) 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ m * ν x) ∧
      ∫⁻ x in (ball (0 : Space d) 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ m * ν x) ≤
        K * ∑' q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}, ∫⁻ x in cube (spaceCorner q) (3 ^ q.1),
          ENNReal.ofReal ((φ x / 3 ^ q.1) ^ m * ν x) := by
  obtain ⟨C₀, hC₀, hcmp⟩ := h.exists_one_le_comparable_hatSet
  obtain ⟨C₂, -, hz⟩ := h.exists_le_zero (3 / 2 * √d)
  set C : ℝ := max C₀ C₂
  have hC1 : 1 ≤ C := hC₀.trans (le_max_left _ _)
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hC₂C : C₂ ≤ C := le_max_right _ _
  have hφ := fun x ↦ (h.radius_pos x).le
  have hν := h.intensity_nonneg
  set f : Space d → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((φ x / ‖x‖) ^ m * ν x)
  set T : ℕ × {m : Fin d → Fin 3 // m ≠ 1} → ℝ≥0∞ := fun q ↦
    ∫⁻ x in cube (spaceCorner q) (3 ^ q.1), ENNReal.ofReal ((φ x / 3 ^ q.1) ^ m * ν x)
  set K₁ : ℝ := 2 ^ d * (C ^ 2) ^ m * C ^ 2 * (3 / 2 * √d) ^ m
  set K₂ : ℝ := 2 ^ m + (C ^ 2) ^ m * C ^ 2
  -- the values on one cube
  have hcube : ∀ (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}), ∀ x ∈ cube (spaceCorner q) (3 ^ q.1),
      ∀ y ∈ cube (spaceCorner q) (3 ^ q.1), φ y ≤ C * φ x ∧ ν y ≤ C * ν x := by
    intro q x hx y hy
    obtain ⟨a1, -, a3, -, -⟩ := hcmp q x hx y (Or.inr hy)
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right hC₀C (hφ x)),
      a3.trans (mul_le_mul_of_nonneg_right hC₀C (hν x))⟩
  have hzero : ∀ x : Space d, ‖x‖ ≤ 3 / 2 * √d →
      φ x ≤ C * φ 0 ∧ φ 0 ≤ C * φ x ∧ ν x ≤ C * ν 0 ∧ ν 0 ≤ C * ν x := by
    intro x hx
    obtain ⟨a1, a2, a3, a4⟩ := hz x hx
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right hC₂C (hφ 0)),
      a2.trans (mul_le_mul_of_nonneg_right hC₂C (hφ x)),
      a3.trans (mul_le_mul_of_nonneg_right hC₂C (hν 0)),
      a4.trans (mul_le_mul_of_nonneg_right hC₂C (hν x))⟩
  have hTlow : ∀ q, T q ≤ ENNReal.ofReal K₁ *
      ∫⁻ x in cube (spaceCorner q) (3 ^ q.1), (ball (0 : Space d) 1)ᶜ.indicator f x := fun q ↦
    setLIntegral_cube_le_compl_ball hd hφ hν h.measurable_radius h.measurable_intensity m hC0 q
      (hcube q)
  refine ⟨ENNReal.ofReal (max K₁ K₂), ENNReal.ofReal_ne_top, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left K₁ K₂)) _)
    refine (tsum_le_tsum hTlow).trans ?_
    rw [ENNReal.tsum_mul_left, ← lintegral_compl_centralCube,
      ← lintegral_indicator measurableSet_ball.compl]
    exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
  · refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right K₁ K₂)) _)
    change ∫⁻ x in (ball (0 : Space d) 1)ᶜ, f x ≤ ENNReal.ofReal K₂ * ∑' q, T q
    have h1 : ∫⁻ x in (centralCube d)ᶜ, f x ≤ ENNReal.ofReal (2 ^ m) * ∑' q, T q :=
      setLIntegral_compl_centralCube_le_tsum hφ hν m
    -- the part of the central cube outside the ball
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℕ × {m : Fin d → Fin 3 // m ≠ 1}, q₀.1 = 0 := by
      refine ⟨(0, ⟨fun _ ↦ 0, fun e ↦ ?_⟩), rfl⟩
      have := congrFun e ⟨0, Nat.pos_of_ne_zero hd⟩
      exact zero_ne_one this
    have h2 : ∫⁻ x in (ball (0 : Space d) 1)ᶜ ∩ centralCube d, f x ≤
        ENNReal.ofReal ((C ^ 2) ^ m * C ^ 2) * T q₀ :=
      setLIntegral_centralCube_le hd hφ hν m hC0 hzero hq₀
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

/-- The terms of the Wiener series and of the sum in (23) are comparable, for a cube on which `φ`
is comparable with its value at a point `a` of the cube, and for which (22) holds at `a`. -/
private theorem wienerTerm_comparable_setLIntegral_cube (hφ : ∀ x, 0 ≤ φ x) (hν : ∀ x, 0 ≤ ν x)
    (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}) {C : ℝ} (hC : 0 ≤ C) {a : Space d}
    (hcube : ∀ x ∈ cube (spaceCorner q) (3 ^ q.1), φ x ≤ C * φ a ∧ φ a ≤ C * φ x)
    {C₁ E : ℝ≥0∞}
    (h1 : E ≤ C₁ * (ENNReal.ofReal (φ a ^ (d - 2)) *
      intensity univ ν (cube (spaceCorner q) (3 ^ q.1))))
    (h2 : ENNReal.ofReal (φ a ^ (d - 2)) * intensity univ ν (cube (spaceCorner q) (3 ^ q.1)) ≤
      C₁ * E) :
    ENNReal.ofReal ((((3 : ℝ) ^ q.1) ^ (d - 2))⁻¹) * E ≤
        C₁ * ENNReal.ofReal (C ^ (d - 2)) * ∫⁻ x in cube (spaceCorner q) (3 ^ q.1),
          ENNReal.ofReal ((φ x / 3 ^ q.1) ^ (d - 2) * ν x) ∧
      ∫⁻ x in cube (spaceCorner q) (3 ^ q.1),
          ENNReal.ofReal ((φ x / 3 ^ q.1) ^ (d - 2) * ν x) ≤
        C₁ * ENNReal.ofReal (C ^ (d - 2)) *
          (ENNReal.ofReal ((((3 : ℝ) ^ q.1) ^ (d - 2))⁻¹) * E) := by
  set s : ℝ := 3 ^ q.1
  have hs0 : 0 < s := by positivity
  set a₀ := spaceCorner q
  set w : ℝ≥0∞ := ENNReal.ofReal ((s ^ (d - 2))⁻¹) with hws
  set T : ℝ≥0∞ := ∫⁻ x in cube a₀ s, ENNReal.ofReal ((φ x / s) ^ (d - 2) * ν x) with hTq
  have hQm := (isCompact_cube a₀ s).measurableSet
  set Λ := intensity univ ν (cube a₀ s) with hΛdef
  have hΛ : Λ = ∫⁻ x in cube a₀ s, ENNReal.ofReal (ν x) := by
    rw [hΛdef, intensity, Measure.restrict_univ, withDensity_apply _ hQm]
  have hint : ∀ c : ℝ, 0 ≤ c → ∫⁻ x in cube a₀ s, ENNReal.ofReal (c * ν x) =
      ENNReal.ofReal c * Λ := by
    intro c hc
    rw [hΛ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [ENNReal.ofReal_mul hc]
  have hφa := hφ a
  have e1 : w * (ENNReal.ofReal (φ a ^ (d - 2)) * Λ) =
      ∫⁻ x in cube a₀ s,
        ENNReal.ofReal ((φ a / s) ^ (d - 2) * ν x) := by
    rw [hint _ (by have := hφ a; positivity), hws, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity),
      div_pow, inv_mul_eq_div]
  have hcmpint : ∀ f g : Space d → ℝ, (∀ x ∈ cube a₀ s, 0 ≤ f x) →
      (∀ x ∈ cube a₀ s, f x ≤ C * g x) →
      ∫⁻ x in cube a₀ s, ENNReal.ofReal ((f x / s) ^ (d - 2) * ν x) ≤
        ENNReal.ofReal (C ^ (d - 2)) *
          ∫⁻ x in cube a₀ s, ENNReal.ofReal ((g x / s) ^ (d - 2) * ν x) := by
    intro f g hf hfg
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hQm fun x hx ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_pow, ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (hf x hx) hs0.le)
        (div_le_div_of_nonneg_right (hfg x hx) hs0.le) _) (hν x))
  constructor
  · calc w * E ≤ w * (C₁ * (ENNReal.ofReal (φ a ^ (d - 2)) * Λ)) :=
          mul_le_mul_right h1 _
      _ = C₁ * (w * (ENNReal.ofReal (φ a ^ (d - 2)) * Λ)) := mul_left_comm _ _ _
      _ ≤ C₁ * (ENNReal.ofReal (C ^ (d - 2)) * T) := by
          rw [e1, hTq]
          exact mul_le_mul_right (hcmpint (fun _ ↦ φ a) φ (fun _ _ ↦ hφa)
            fun x hx ↦ (hcube x hx).2) _
      _ = _ := (mul_assoc _ _ _).symm
  · calc T ≤ ENNReal.ofReal (C ^ (d - 2)) *
          (w * (ENNReal.ofReal (φ a ^ (d - 2)) * Λ)) := by
          rw [e1, hTq]
          exact hcmpint φ (fun _ ↦ φ a) (fun x _ ↦ hφ x)
            fun x hx ↦ (hcube x hx).1
      _ ≤ ENNReal.ofReal (C ^ (d - 2)) * (w * (C₁ * E)) :=
          mul_le_mul_right (mul_le_mul_right h2 _) _
      _ = _ := by ring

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
  obtain ⟨C₂, hC₂, hcmp⟩ := h.exists_one_le_comparable_hatSet
  have hC₂0 : 0 ≤ C₂ := zero_le_one.trans hC₂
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
    have ha := corner_mem_cube (spaceCorner q) (show (0 : ℝ) ≤ 3 ^ q.1 by positivity)
    obtain ⟨h1, h2⟩ := h22 P N hN q _ ha
    refine wienerTerm_comparable_setLIntegral_cube (fun x ↦ (h.radius_pos x).le)
      h.intensity_nonneg q hC₂0 (fun x hx ↦ ?_) h1 h2
    obtain ⟨b1, b2, -, -, -⟩ := hcmp q _ ha x (Or.inr hx)
    exact ⟨b1, b2⟩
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

/-- The zero-one law for the Wiener series of the archipelago: it is finite with probability `0`
or `1`, and it is finite almost surely if and only if its expected value is finite. -/
private theorem wienerSeries_zero_one (hd : 3 ≤ d) (h : AdmissibleInSpace φ ν) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Space d)}
    (hN : IsPoissonProcess P N (intensity univ ν)) :
    (P {ω | wienerSeriesAtInfinity (archipelago univ φ (N ω)) ≠ ∞} = 0 ∨
        P {ω | wienerSeriesAtInfinity (archipelago univ φ (N ω)) ≠ ∞} = 1) ∧
      (∫⁻ ω, wienerSeriesAtInfinity (archipelago univ φ (N ω)) ∂P ≠ ∞ ↔
        ∀ᵐ ω ∂P, wienerSeriesAtInfinity (archipelago univ φ (N ω)) ≠ ∞) := by
  have := sigmaFinite_intensity (univ : Set (Space d)) ν
  have hd0 : d ≠ 0 := by omega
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
  exact ⟨h01, hiff⟩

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
  obtain ⟨C, -, h23⟩ := h.lintegral_wienerSeries hd
  obtain ⟨h23a, h23b⟩ := h23 P N hN
  set I := ∫⁻ x in (ball (0 : Space d) 1)ᶜ, ENNReal.ofReal ((φ x / ‖x‖) ^ (d - 2) * ν x)
  set S := {ω | AvoidableInSpace (archipelago univ φ (N ω))}
  have hfin : ∀ K ⊆ (univ : Set (Space d)), IsCompact K → intensity univ ν K < ∞ :=
    fun K _ hK ↦ h.intensity_lt_top hK
  have := sigmaFinite_intensity (univ : Set (Space d)) ν
  obtain ⟨h01, hiff⟩ := wienerSeries_zero_one hd h hN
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
