/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Defs
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Whitney decompositions of the unit ball

The cubes of `Defs.lean`, the consequences of `IsWhitney` (comparison of `1 - |x|`, of the distance
to a point of the sphere and of the weight of the series (13) on a cube, bounded overlap, sums of
integrals over the cubes), which are used for every decomposition, and the existence of a
decomposition by maximal dyadic cubes. The decompositions are those of Carroll, O'Donovan and
Ortega-Cerdà, *On Lundh's percolation diffusion*, p. 1991. Blueprint: `blueprint/M03_Whitney.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {a : ℕ → Space d} {ℓ : ℕ → ℝ} {k : ℕ} {x y : Space d}

/-! ### Cubes -/

/-- The centre of the cube with lowest corner `a` and side `ℓ`. -/
def cubeCenter (a : Space d) (ℓ : ℝ) : Space d := WithLp.toLp 2 fun i ↦ (a i + ℓ / 2 : ℝ)

/-- The neighbourhood of radius `ℓ / 4` of the cube with side `ℓ`. -/
def fatCube (a : Space d) (ℓ : ℝ) : Set (Space d) := cthickening (ℓ / 4) (cube a ℓ)

/-- A cube is the preimage of an order interval of `ℝ^d`. -/
theorem cube_eq_preimage (a : Space d) (ℓ : ℝ) :
    cube a ℓ = WithLp.ofLp ⁻¹' Icc (fun i ↦ a i) fun i ↦ a i + ℓ := by
  ext x
  simp only [cube, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, forall_and]

/-- The interior of a cube is the open cube. -/
theorem interior_cube (a : Space d) (ℓ : ℝ) :
    interior (cube a ℓ) = {x | ∀ i, a i < x i ∧ x i < a i + ℓ} := by
  have h := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).toHomeomorph.preimage_interior
    (Icc (fun i ↦ a i) fun i ↦ a i + ℓ)
  rw [cube_eq_preimage]
  refine h.symm.trans ?_
  rw [← pi_univ_Icc, interior_pi_set finite_univ]
  ext x
  simp [interior_Icc, forall_and]

/-- A bound on the coordinates of `x - y` gives a bound on the distance. -/
theorem dist_le_sqrt_mul_of_forall_abs_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, |x i - y i| ≤ r) :
    dist x y ≤ √d * r := by
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq hr, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin d, r ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = d * r ^ 2 := by simp

/-- Cubes are compact. -/
theorem isCompact_cube (a : Space d) (ℓ : ℝ) : IsCompact (cube a ℓ) := by
  rw [cube_eq_preimage]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).toHomeomorph.isCompact_preimage.2
    isCompact_Icc

/-- A point of the fat cube is within `ℓ / 4` of a point of the cube. -/
theorem exists_mem_cube_dist_le_of_mem_fatCube {a y : Space d} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hy : y ∈ fatCube a ℓ) : ∃ z ∈ cube a ℓ, dist y z ≤ ℓ / 4 := by
  rw [fatCube, (isCompact_cube _ _).cthickening_eq_biUnion_closedBall (by positivity)] at hy
  simpa only [mem_iUnion₂, mem_closedBall, exists_prop] using hy

/-- The volume of a cube. -/
theorem volume_cube {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a : Space d) :
    volume (cube a ℓ) = ENNReal.ofReal (ℓ ^ d) := by
  rw [cube_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [ENNReal.ofReal_pow hℓ]

/-- Cubes are convex. -/
theorem convex_cube (a : Space d) (ℓ : ℝ) : Convex ℝ (cube a ℓ) := by
  rw [cube_eq_preimage]
  exact (convex_Icc _ _).linear_preimage
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).toLinearEquiv.toLinearMap

/-- The boundary of a cube is a null set. -/
theorem volume_cube_diff_interior (a : Space d) (ℓ : ℝ) :
    volume (cube a ℓ \ interior (cube a ℓ)) = 0 :=
  measure_mono_null (sdiff_subset_sdiff_left subset_closure)
    ((convex_cube a ℓ).addHaar_frontier volume)

/-- The diameter of a cube is `√d ℓ`. -/
theorem dist_le_of_mem_cube {a : Space d} {ℓ : ℝ} (hx : x ∈ cube a ℓ) (hy : y ∈ cube a ℓ) :
    dist x y ≤ √d * ℓ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim x y]
  have hℓ : 0 ≤ ℓ := by
    have h := hx ⟨0, hd⟩
    linarith [h.1, h.2]
  refine dist_le_sqrt_mul_of_forall_abs_le hℓ fun i ↦ abs_sub_le_iff.2 ?_
  constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

/-- A cube contains the ball of radius `ℓ / 2` around its centre. -/
theorem closedBall_cubeCenter_subset (a : Space d) (ℓ : ℝ) :
    closedBall (cubeCenter a ℓ) (ℓ / 2) ⊆ cube a ℓ := by
  intro x hx i
  have h : |x i - (a i + ℓ / 2)| ≤ ℓ / 2 := by
    have := (PiLp.norm_apply_le (x - cubeCenter a ℓ) i).trans (mem_closedBall_iff_norm.1 hx)
    simpa [cubeCenter] using this
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- The lowest corner of a cube with nonnegative side lies in it. -/
theorem corner_mem_cube (a : Space d) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : a ∈ cube a ℓ :=
  fun _ ↦ ⟨le_rfl, le_add_of_nonneg_right hℓ⟩

/-- Cubes with disjoint interiors are almost disjoint for an absolutely continuous measure. -/
theorem aedisjoint_cube {a b : Space d} {ℓ m : ℝ}
    (h : Disjoint (interior (cube a ℓ)) (interior (cube b m))) {μ : Measure (Space d)}
    (hμ : μ ≪ volume) : AEDisjoint μ (cube a ℓ) (cube b m) := by
  refine hμ (measure_mono_null ?_ (measure_union_null (volume_cube_diff_interior a ℓ)
    (volume_cube_diff_interior b m)))
  rintro x ⟨hx, hy⟩
  by_cases hx' : x ∈ interior (cube a ℓ)
  · exact Or.inr ⟨hy, disjoint_left.1 h hx'⟩
  · exact Or.inl ⟨hx, hx'⟩

/-! ### Consequences of the definition -/

namespace IsWhitney

/-- The cubes lie in the ball. -/
theorem subset_ball (h : IsWhitney a ℓ) (k : ℕ) : cube (a k) (ℓ k) ⊆ ball 0 1 := by
  exact h.iUnion_eq ▸ subset_iUnion (fun k ↦ cube (a k) (ℓ k)) k

/-- On a Whitney cube, `1 - |x| ≤ 5 diam Q`. -/
theorem one_sub_norm_le (h : IsWhitney a ℓ) (hx : x ∈ cube (a k) (ℓ k)) :
    1 - ‖x‖ ≤ 5 * (√d * ℓ k) := by
  obtain ⟨z, hz, hz'⟩ := h.le_diam k
  have h1 := dist_le_of_mem_cube hz hx
  have h2 := norm_sub_norm_le z x
  rw [← dist_eq_norm] at h2
  linarith

/-- `diam Q ≤ ρ(τ)`: the distance from a cube to a point of the sphere. -/
theorem le_infDist (h : IsWhitney a ℓ) (k : ℕ) (τ : sphere (0 : Space d) 1) :
    √d * ℓ k ≤ infDist (τ : Space d) (cube (a k) (ℓ k)) := by
  refine (Metric.le_infDist ⟨_, corner_mem_cube (a k) (h.pos k).le⟩).2 fun y hy ↦ ?_
  have h1 := h.diam_le k y hy
  have h2 := norm_sub_norm_le (τ : Space d) y
  rw [← dist_eq_norm, norm_eq_of_mem_sphere τ] at h2
  linarith

/-- `|x - τ| ≤ 2 ρ(τ)` for `x` in the cube. -/
theorem dist_le_two_mul_infDist (h : IsWhitney a ℓ) (hx : x ∈ cube (a k) (ℓ k))
    (τ : sphere (0 : Space d) 1) : dist x τ ≤ 2 * infDist (τ : Space d) (cube (a k) (ℓ k)) := by
  have h1 : dist x τ - √d * ℓ k ≤ infDist (τ : Space d) (cube (a k) (ℓ k)) := by
    refine (Metric.le_infDist ⟨x, hx⟩).2 fun y hy ↦ ?_
    have := dist_triangle x y τ
    rw [dist_comm (τ : Space d)]
    linarith [dist_le_of_mem_cube hx hy]
  linarith [h.le_infDist k τ]

/-- Integrals over the ball are sums of integrals over the cubes. -/
theorem lintegral_ball_eq_tsum (h : IsWhitney a ℓ) (μ : Measure (Space d)) (hμ : μ ≪ volume)
    (f : Space d → ℝ≥0∞) :
    ∫⁻ x in ball 0 1, f x ∂μ = ∑' k, ∫⁻ x in cube (a k) (ℓ k), f x ∂μ := by
  rw [← h.iUnion_eq]
  exact lintegral_iUnion₀ (fun k ↦ (isCompact_cube _ _).measurableSet.nullMeasurableSet)
    (fun j k hjk ↦ aedisjoint_cube (h.disjoint j k hjk) hμ) f

/-- A cube `Qⱼ` that has a point close to a point of `Qₖ`, on the scale of the distances to the
sphere, has a comparable side and lies in a ball around `Qₖ` of radius comparable with its side. -/
private lemma neighbour_side_le_and_subset (h : IsWhitney a ℓ) (hd : d ≠ 0) {S : ℝ} (hS : 0 ≤ S)
    {j : ℕ} (hx : x ∈ cube (a j) (ℓ j)) (hy : y ∈ cube (a k) (ℓ k))
    (hRx : dist x y ≤ S * (1 - ‖x‖)) (hRy : dist x y ≤ S * (1 - ‖y‖)) :
    ℓ k ≤ 5 * (1 + S) * ℓ j ∧
      cube (a j) (ℓ j) ⊆ closedBall (a k) (√d * (5 * (1 + S) + 5 * S + 1) * ℓ k) := by
  have hsd : 0 < √d := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd)
  have hk := h.pos k
  have hx1 := h.diam_le j x hx
  have hy1 := h.diam_le k y hy
  have hx5 := h.one_sub_norm_le hx
  have hy5 := h.one_sub_norm_le hy
  have h1 : 1 - ‖x‖ ≤ (1 + S) * (1 - ‖y‖) := by
    have := norm_sub_norm_le y x
    rw [← dist_eq_norm, dist_comm] at this
    linarith
  have h2 : 1 - ‖y‖ ≤ (1 + S) * (1 - ‖x‖) := by
    have := norm_sub_norm_le x y
    rw [← dist_eq_norm] at this
    linarith
  have hjk : ℓ j ≤ 5 * (1 + S) * ℓ k := by
    refine le_of_mul_le_mul_left ?_ hsd
    calc √d * ℓ j ≤ (1 + S) * (1 - ‖y‖) := hx1.trans h1
      _ ≤ (1 + S) * (5 * (√d * ℓ k)) := by gcongr
      _ = √d * (5 * (1 + S) * ℓ k) := by ring
  have hkj : ℓ k ≤ 5 * (1 + S) * ℓ j := by
    refine le_of_mul_le_mul_left ?_ hsd
    calc √d * ℓ k ≤ (1 + S) * (1 - ‖x‖) := hy1.trans h2
      _ ≤ (1 + S) * (5 * (√d * ℓ j)) := by gcongr
      _ = √d * (5 * (1 + S) * ℓ j) := by ring
  refine ⟨hkj, fun z hz ↦ mem_closedBall.2 ?_⟩
  have hzx := dist_le_of_mem_cube hz hx
  have hya := dist_le_of_mem_cube hy (corner_mem_cube (a k) hk.le)
  have hxy5 : dist x y ≤ S * (5 * (√d * ℓ k)) := hRy.trans (by gcongr)
  have hzj : √d * ℓ j ≤ √d * (5 * (1 + S) * ℓ k) := by gcongr
  calc dist z (a k) ≤ dist z x + dist x y + dist y (a k) := dist_triangle4 _ _ _ _
    _ ≤ √d * (5 * (1 + S) * ℓ k) + S * (5 * (√d * ℓ k)) + √d * ℓ k := by
        gcongr; exact hzx.trans hzj
    _ = √d * (5 * (1 + S) + 5 * S + 1) * ℓ k := by ring

/-- Volume count: cubes of side at least `r` that lie in a ball of radius `R` are boundedly many. -/
private lemma card_mul_pow_le (h : IsWhitney a ℓ) (s : Finset ℕ) {r R : ℝ} (hr : 0 ≤ r)
    (hR : 0 ≤ R) (c : Space d) (hs : ∀ j ∈ s, r ≤ ℓ j ∧ cube (a j) (ℓ j) ⊆ closedBall c R) :
    (s.card : ℝ) * r ^ d ≤ R ^ d * (volume (ball (0 : Space d) 1)).toReal := by
  have hvol : (s.card : ℝ≥0∞) * ENNReal.ofReal (r ^ d) ≤ volume (closedBall c R) := by
    calc (s.card : ℝ≥0∞) * ENNReal.ofReal (r ^ d) = ∑ _j ∈ s, ENNReal.ofReal (r ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ s, volume (cube (a j) (ℓ j)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [volume_cube (h.pos j).le]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr (hs j hj).1 d)
      _ = volume (⋃ j ∈ s, cube (a j) (ℓ j)) :=
          (measure_biUnion_finset₀
            (fun i _ j _ hij ↦ aedisjoint_cube (h.disjoint i j hij) .rfl)
            fun j _ ↦ (isCompact_cube _ _).measurableSet.nullMeasurableSet).symm
      _ ≤ _ := measure_mono (iUnion₂_subset fun j hj ↦ (hs j hj).2)
  rwa [Measure.addHaar_closedBall _ _ hR, finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : Space d)) (r := 1)).ne,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol

/-- Bounded overlap: a cube has at most `N` neighbours `Qⱼ` with points `x ∈ Qⱼ`, `y ∈ Qₖ` whose
distance is at most `R` times their distances to the sphere; `N` depends only on `d` and `R`. -/
theorem exists_encard_neighbours_le (hd : d ≠ 0) (R : ℝ) :
    ∃ N : ℕ, ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ → ∀ k,
      {j | ∃ x ∈ cube (a j) (ℓ j), ∃ y ∈ cube (a k) (ℓ k),
        dist x y ≤ R * (1 - ‖x‖) ∧ dist x y ≤ R * (1 - ‖y‖)}.encard ≤ N := by
  set S : ℝ := max R 0
  have hS0 : 0 ≤ S := le_max_right _ _
  set C : ℝ := √d * (5 * (1 + S) + 5 * S + 1)
  set σ : ℝ := (volume (ball (0 : Space d) 1)).toReal with hσ
  set N : ℕ := ⌈(5 * (1 + S) * C) ^ d * σ⌉₊
  refine ⟨N, fun a ℓ h k ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, ht, hcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have htf : t.Finite := finite_of_encard_eq_coe (k := N + 1) (by exact_mod_cast hcard)
  have hcard' : htf.toFinset.card = N + 1 := by
    rw [htf.encard_eq_coe_toFinset_card] at hcard
    exact_mod_cast hcard
  set r : ℝ := ℓ k / (5 * (1 + S)) with hr
  have hk := h.pos k
  have hr0 : 0 < r := by positivity
  have key : ∀ j ∈ htf.toFinset, r ≤ ℓ j ∧ cube (a j) (ℓ j) ⊆ closedBall (a k) (C * ℓ k) := by
    intro j hj
    obtain ⟨x, hx, y, hy, hxy, hxy'⟩ := ht (htf.mem_toFinset.1 hj)
    have hu : 0 ≤ 1 - ‖x‖ :=
      le_trans (mul_nonneg (Real.sqrt_nonneg _) (h.pos j).le) (h.diam_le j x hx)
    have hv : 0 ≤ 1 - ‖y‖ := le_trans (mul_nonneg (Real.sqrt_nonneg _) hk.le) (h.diam_le k y hy)
    obtain ⟨hkj, hsub⟩ := neighbour_side_le_and_subset h hd hS0 hx hy
      (hxy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu))
      (hxy'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hv))
    refine ⟨?_, hsub⟩
    rw [hr, div_le_iff₀ (by positivity)]
    linarith
  have hC0 : 0 ≤ C := by positivity
  have hcount := card_mul_pow_le h htf.toFinset hr0.le (mul_nonneg hC0 hk.le) (a k) key
  have hCl : C * ℓ k = 5 * (1 + S) * C * r := by
    rw [hr]; field_simp
  rw [← hσ, hcard', hCl, mul_pow, mul_right_comm] at hcount
  have h1 := le_of_mul_le_mul_right hcount (pow_pos hr0 d)
  have h2 : ((5 * (1 + S) * C) ^ d * σ : ℝ) ≤ N := Nat.le_ceil _
  have h3 := h1.trans h2
  rw [Nat.cast_add_one] at h3
  linarith

/-- Only finitely many cubes have side at least `η > 0`. -/
theorem finite_le_side (h : IsWhitney a ℓ) {η : ℝ} (hη : 0 < η) :
    {k | η ≤ ℓ k}.Finite := by
  have hv (k : ℕ) : volume (interior (cube (a k) (ℓ k))) = ENNReal.ofReal (ℓ k ^ d) := by
    rw [measure_interior_of_null_frontier ((convex_cube _ _).addHaar_frontier volume),
      volume_cube (h.pos k).le]
  refine (Measure.finite_const_le_meas_of_disjoint_iUnion volume
    (ε := ENNReal.ofReal (η ^ d)) (by simpa using pow_pos hη d)
    (As := fun k ↦ interior (cube (a k) (ℓ k)))
    (fun k ↦ isOpen_interior.measurableSet) (fun j k hjk ↦ h.disjoint j k hjk) ?_).subset ?_
  · refine ((measure_mono (iUnion_subset fun k ↦ interior_subset.trans ?_)).trans_lt
      (measure_ball_lt_top (x := (0 : Space d)) (r := 1))).ne
    exact h.subset_ball k
  · intro k hk
    simp only [mem_ofPred_eq, hv]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hη.le hk d)

/-- The weight `ℓ² / ρ(τ)^d` of the series (13) is comparable with
`(1 - |x|²)² / |x - τ|^d` for `x` in the cube. -/
theorem weight_comparable (d : ℕ) (hd : d ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ k, ∀ x ∈ cube (a k) (ℓ k), ∀ τ : sphere (0 : Space d) 1,
        ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d
            ≤ C * ((1 - ‖x‖ ^ 2) ^ 2 / ‖x - τ‖ ^ d) ∧
          (1 - ‖x‖ ^ 2) ^ 2 / ‖x - τ‖ ^ d
            ≤ C * (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  refine ⟨2 ^ d / d + 100 * d, by positivity, fun a ℓ h k x hx τ ↦ ?_⟩
  set s : ℝ := √d * ℓ k with hs
  have hk := h.pos k
  have hs0 : 0 < s := mul_pos (Real.sqrt_pos.2 hd0) hk
  have hs2 : s ^ 2 = d * ℓ k ^ 2 := by rw [hs, mul_pow, Real.sq_sqrt hd0.le]
  set ρ := infDist (τ : Space d) (cube (a k) (ℓ k))
  have hρs : s ≤ ρ := h.le_infDist k τ
  have hρ : 0 < ρ := hs0.trans_le hρs
  have hρr : ρ ≤ ‖x - τ‖ := by
    rw [← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem hx
  have hr : 0 < ‖x - τ‖ := hρ.trans_le hρr
  have hr2 : ‖x - τ‖ ≤ 2 * ρ := by
    rw [← dist_eq_norm]; exact h.dist_le_two_mul_infDist hx τ
  have hu : s ≤ 1 - ‖x‖ := h.diam_le k x hx
  have hu5 : 1 - ‖x‖ ≤ 5 * s := h.one_sub_norm_le hx
  have hx0 := norm_nonneg x
  have hv : s ≤ 1 - ‖x‖ ^ 2 := by nlinarith
  have hv10 : 1 - ‖x‖ ^ 2 ≤ 10 * s := by nlinarith
  have hv1 : s ^ 2 ≤ (1 - ‖x‖ ^ 2) ^ 2 := pow_le_pow_left₀ hs0.le hv 2
  have hv2 : (1 - ‖x‖ ^ 2) ^ 2 ≤ 100 * s ^ 2 := by
    calc (1 - ‖x‖ ^ 2) ^ 2 ≤ (10 * s) ^ 2 := pow_le_pow_left₀ (hs0.le.trans hv) hv10 2
      _ = 100 * s ^ 2 := by ring
  have hC1 : (2 : ℝ) ^ d / d ≤ 2 ^ d / d + 100 * d := le_add_of_nonneg_right (by positivity)
  have hC2 : (100 : ℝ) * d ≤ 2 ^ d / d + 100 * d := le_add_of_nonneg_left (by positivity)
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hC1 (by positivity))
    have h1 : s ^ 2 / (2 ^ d * ρ ^ d) ≤ (1 - ‖x‖ ^ 2) ^ 2 / ‖x - τ‖ ^ d := by
      rw [← mul_pow 2 ρ]
      exact div_le_div₀ (sq_nonneg _) hv1 (pow_pos hr d) (pow_le_pow_left₀ hr.le hr2 d)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [hs2]
    field_simp
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hC2 (by positivity))
    calc (1 - ‖x‖ ^ 2) ^ 2 / ‖x - τ‖ ^ d ≤ 100 * s ^ 2 / ρ ^ d :=
          div_le_div₀ (by positivity) hv2 (pow_pos hρ d) (pow_le_pow_left₀ hρ.le hρr d)
      _ = 100 * d * (ℓ k ^ 2 / ρ ^ d) := by rw [hs2]; ring

end IsWhitney

/-! ### Existence -/

/-- The lowest corner of the closure of the dyadic cube of level `k` at position `m`. -/
private def dyadicCorner (k : ℤ) (m : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 fun i ↦ (m i * 2 ^ k : ℝ)

private lemma mem_cube_of_mem_dyadicCube {k : ℤ} {m : Fin d → ℤ}
    (h : WithLp.ofLp x ∈ TauCeti.dyadicCube k m) : x ∈ cube (dyadicCorner k m) (2 ^ k) := by
  rw [TauCeti.dyadicCube_eq_pi] at h
  intro i
  have hi := h i (mem_univ i)
  simp only [mem_Ico, add_one_mul] at hi
  exact ⟨hi.1, hi.2.le⟩

private lemma interior_cube_dyadicCorner_subset {k : ℤ} {m : Fin d → ℤ}
    (h : x ∈ interior (cube (dyadicCorner k m) (2 ^ k))) :
    WithLp.ofLp x ∈ TauCeti.dyadicCube k m := by
  rw [interior_cube] at h
  rw [TauCeti.dyadicCube_eq_pi]
  intro i _
  rw [mem_Ico, add_one_mul]
  exact ⟨(h i).1.le, (h i).2⟩

private lemma dyadicCorner_mem_dyadicCube (k : ℤ) (m : Fin d → ℤ) :
    WithLp.ofLp (dyadicCorner k m) ∈ TauCeti.dyadicCube k m := by
  rw [TauCeti.dyadicCube_eq_pi]
  intro i _
  exact ⟨le_rfl, mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos k)⟩

/-- The dyadic cubes of level `≤ 0` whose diameter is at most their distance to the sphere. -/
private def goodCubes (d : ℕ) : Set (ℤ × (Fin d → ℤ)) :=
  {p | p.1 ≤ 0 ∧ ∀ x ∈ cube (dyadicCorner p.1 p.2) (2 ^ p.1), √d * 2 ^ p.1 ≤ 1 - ‖x‖}

private lemma cube_subset_ball_of_mem_goodCubes (hd : d ≠ 0) {p : ℤ × (Fin d → ℤ)}
    (hp : p ∈ goodCubes d) : cube (dyadicCorner p.1 p.2) (2 ^ p.1) ⊆ ball 0 1 := by
  intro x hx
  have h1 := hp.2 x hx
  have hsd : 0 < √d := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd)
  have h2 : 0 < √d * (2 : ℝ) ^ p.1 := mul_pos hsd (zpow_pos two_pos _)
  rw [mem_ball_zero_iff]; linarith

/-- Every point of the ball lies in a good dyadic cube. -/
private lemma exists_dyadicIndex_mem_goodCubes (hd : d ≠ 0) (hx : x ∈ ball (0 : Space d) 1) :
    ∃ k : ℤ, (k, TauCeti.dyadicIndex k (WithLp.ofLp x)) ∈ goodCubes d := by
  have hsd : 0 < √d := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd)
  rw [mem_ball_zero_iff] at hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (y := (1 / 2 : ℝ))
    (x := (1 - ‖x‖) / (2 * √d)) (div_pos (by linarith) (by positivity)) (by norm_num)
  have h2 : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2) ^ n := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [← h2, lt_div_iff₀ (by positivity)] at hn
  set k : ℤ := -(n : ℤ)
  have hxm := TauCeti.mem_dyadicCube_dyadicIndex k (WithLp.ofLp x)
  refine ⟨k, by omega, fun z hz ↦ ?_⟩
  have h1 := dist_le_of_mem_cube hz (mem_cube_of_mem_dyadicCube hxm)
  have h3 := norm_sub_norm_le z x
  rw [← dist_eq_norm] at h3
  dsimp only at h1 ⊢
  linarith

/-- A maximal good cube is at distance at most `4` diameters from the sphere, because its father is
not good. -/
private lemma exists_one_sub_norm_le_of_maximal (hd : d ≠ 0) {U : Set (ℤ × (Fin d → ℤ))}
    (hU : U ⊆ goodCubes d)
    (hdisj : U.PairwiseDisjoint fun p ↦ TauCeti.dyadicCube p.1 p.2)
    (hmax : ∀ p ∈ goodCubes d, ∃ q ∈ U, TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube q.1 q.2)
    {p : ℤ × (Fin d → ℤ)} (hp : p ∈ U) :
    ∃ z ∈ cube (dyadicCorner p.1 p.2) (2 ^ p.1), 1 - ‖z‖ ≤ 4 * (√d * 2 ^ p.1) := by
  have hsd : 1 ≤ √d :=
    Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd)
  obtain ⟨k, m⟩ := p
  have hk : k ≤ 0 := (hU hp).1
  have hz₀ := dyadicCorner_mem_dyadicCube k m
  refine (hk.eq_or_lt).elim (fun h0 ↦ ⟨_, mem_cube_of_mem_dyadicCube hz₀, ?_⟩) fun hk ↦ ?_
  · have := norm_nonneg (dyadicCorner k m)
    dsimp only
    rw [h0] at this ⊢
    rw [zpow_zero]; linarith
  set m' := TauCeti.dyadicIndex (k + 1) (WithLp.ofLp (dyadicCorner k m))
  have hfather : TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube (k + 1) m' :=
    TauCeti.dyadicCube_subset_dyadicCube (by omega) hz₀
  have hnot : (k + 1, m') ∉ goodCubes d := by
    intro hF
    obtain ⟨q, hq, hFq⟩ := hmax _ hF
    have hpq : (k, m) = q := by
      by_contra hne
      exact disjoint_left.1 (hdisj hp hq hne) hz₀ (hFq (hfather hz₀))
    subst hpq
    have hv := measure_mono (μ := volume) hFq
    rw [TauCeti.volume_dyadicCube, TauCeti.volume_dyadicCube, Fintype.card_fin,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hv
    exact hv.not_gt (pow_lt_pow_left₀ (zpow_lt_zpow_right₀ one_lt_two (lt_add_one k))
      (by positivity) hd)
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ cube (dyadicCorner (k + 1) m') (2 ^ (k + 1)),
      1 - ‖z‖ < √d * 2 ^ (k + 1) := by
    by_contra! h
    exact hnot ⟨by dsimp only; omega, h⟩
  refine ⟨_, mem_cube_of_mem_dyadicCube hz₀, ?_⟩
  have h1 := dist_le_of_mem_cube hz (mem_cube_of_mem_dyadicCube (hfather hz₀))
  have h3 := norm_sub_norm_le z (dyadicCorner k m)
  rw [← dist_eq_norm] at h3
  have h4 : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := zpow_add_one₀ two_ne_zero k
  rw [h4] at h1 hz'
  dsimp only
  linarith

/-- The open unit ball is not a finite union of closed cubes, since it is not closed. -/
private lemma ball_ne_biUnion_cube (hd : d ≠ 0) {ι : Type*} {s : Set ι} (hs : s.Finite)
    (b : ι → Space d) (m : ι → ℝ) : ball (0 : Space d) 1 ≠ ⋃ i ∈ s, cube (b i) (m i) := by
  intro heq
  have hclosed : IsClosed (ball (0 : Space d) 1) := by
    rw [heq]
    exact (hs.isCompact_biUnion fun i _ ↦ isCompact_cube _ _).isClosed
  have huniv := IsClopen.eq_univ ⟨hclosed, isOpen_ball⟩ ⟨0, mem_ball_self one_pos⟩
  have h1 : EuclideanSpace.single (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d) (1 : ℝ)
      ∈ ball (0 : Space d) 1 := huniv ▸ mem_univ _
  simp at h1

/-- **Whitney decompositions of the unit ball exist.** -/
theorem exists_isWhitney (hd : d ≠ 0) :
    ∃ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ := by
  let Q (p : ℤ × (Fin d → ℤ)) : Set (Space d) := cube (dyadicCorner p.1 p.2) (2 ^ p.1)
  obtain ⟨U, hUT, hdisj, hmax⟩ :=
    TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset (T := goodCubes d) (N := 0)
      fun p hp ↦ hp.1
  have hsub : ∀ p ∈ U, Q p ⊆ ball 0 1 := fun p hp ↦
    cube_subset_ball_of_mem_goodCubes hd (hUT hp)
  have hcover : ball (0 : Space d) 1 ⊆ ⋃ p ∈ U, Q p := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_dyadicIndex_mem_goodCubes hd hx
    have hxm := TauCeti.mem_dyadicCube_dyadicIndex k (WithLp.ofLp x)
    obtain ⟨p, hp, hpsub⟩ := hmax _ hk
    exact mem_iUnion₂.2 ⟨p, hp, mem_cube_of_mem_dyadicCube (hpsub hxm)⟩
  have hinf : U.Infinite := fun hfin ↦
    ball_ne_biUnion_cube hd hfin _ _ (hcover.antisymm (iUnion₂_subset hsub))
  have := hinf.to_subtype
  obtain ⟨_⟩ := nonempty_denumerable U
  let e : ℕ ≃ U := (Denumerable.eqv U).symm
  refine ⟨fun n ↦ dyadicCorner (e n).val.1 (e n).val.2, fun n ↦ 2 ^ (e n).val.1,
    ⟨fun n ↦ zpow_pos two_pos _, fun j k hjk ↦ ?_, ?_, fun n ↦ (hUT (e n).property).2,
      fun n ↦ exists_one_sub_norm_le_of_maximal hd hUT hdisj hmax (e n).property⟩⟩
  · have hne : (e j).val ≠ (e k).val := fun h ↦ hjk (e.injective (Subtype.ext h))
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    exact disjoint_left.1 (hdisj (e j).property (e k).property hne)
      (interior_cube_dyadicCorner_subset hx)
      (interior_cube_dyadicCorner_subset hx')
  · refine (iUnion_subset fun n ↦ hsub _ (e n).property).antisymm (hcover.trans ?_)
    refine iUnion₂_subset fun p hp x hx ↦ mem_iUnion.2 ⟨e.symm ⟨p, hp⟩, ?_⟩
    rw [e.apply_symm_apply]
    exact hx

end PD
