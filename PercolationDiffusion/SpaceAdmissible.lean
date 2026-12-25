/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.RandomCapacity
public import PercolationDiffusion.SpaceCubes

/-!
# Consequences of the assumptions of Section 5

The assumptions `AdmissibleInSpace φ ν` on the radius and the density of the obstacles give, on the
cubes of Section 5: comparability of `φ` and `ν` along Harnack chains and between a cube and the
centres of the obstacles that meet it, the bound `s² φ^(d-2) ν ≤ M` on a cube of side `s`, bounded
overlap of the sets `Q̂`, closedness of the archipelago, and measurability of the capacities.

These are the versions in space of the lemmas of `Admissible.lean`. Reference: Section 5 of the
paper; blueprint `blueprint/M11_Space.md`, Part B.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {φ ν : Space d → ℝ}

/-- Harnack chains in space: the values of `φ` and of `ν` are comparable at the end points of a
segment that is not long in comparison with the distance to the origin, along the whole segment. -/
theorem AdmissibleInSpace.exists_comparable (h : AdmissibleInSpace φ ν) (R : ℝ) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Space d, dist x y ≤ R * (1 + ‖x‖) →
      (∀ z ∈ segment ℝ x y, κ * (1 + ‖x‖) ≤ 1 + ‖z‖) →
        φ y ≤ C * φ x ∧ φ x ≤ C * φ y ∧ ν y ≤ C * ν x ∧ ν x ≤ C * ν y := by
  obtain ⟨C₀, hC₀, hcomp⟩ := h.comparable
  have hC₀0 : 0 < C₀ := one_pos.trans hC₀
  have step : ∀ z w : Space d, dist z w < (1 + ‖z‖) / 2 →
      (φ w ≤ C₀ * φ z ∧ φ z ≤ C₀ * φ w) ∧ ν w ≤ C₀ * ν z ∧ ν z ≤ C₀ * ν w := by
    intro z w hzw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hcomp z w (by rwa [mem_ball, dist_comm])
    rw [one_div_mul_eq_div, div_le_iff₀' hC₀0] at h1 h3
    exact ⟨⟨h2, h1⟩, h4, h3⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |R| / κ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hnR : 2 * R < κ * n := by
    rw [div_lt_iff₀ hκ] at hn
    linarith [le_abs_self R]
  refine ⟨C₀ ^ n, pow_pos hC₀0 _, fun x y hxy hseg ↦ ?_⟩
  set z : ℕ → Space d := fun i ↦ AffineMap.lineMap x y ((i : ℝ) / n) with hz
  have hzmem : ∀ i ≤ n, z i ∈ segment ℝ x y := fun i hi ↦ by
    rw [segment_eq_image_lineMap]
    exact ⟨(i : ℝ) / n, ⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast hi)⟩, rfl⟩
  have hzd : ∀ i, dist (z i) (z (i + 1)) = dist x y / n := by
    intro i
    rw [hz]
    simp only [dist_lineMap_lineMap]
    rw [Real.dist_eq, show (i : ℝ) / n - ((i + 1 : ℕ) : ℝ) / n = -(1 / n) by push_cast; ring,
      abs_neg, abs_of_pos (by positivity)]
    ring
  have key : ∀ i ≤ n, (φ (z i) ≤ C₀ ^ i * φ x ∧ φ x ≤ C₀ ^ i * φ (z i)) ∧
      ν (z i) ≤ C₀ ^ i * ν x ∧ ν x ≤ C₀ ^ i * ν (z i) := by
    intro i
    induction i with
    | zero => intro _; simp [hz]
    | succ i ih =>
      intro hi
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ih (by omega)
      have hlt : dist (z i) (z (i + 1)) < (1 + ‖z i‖) / 2 := by
        rw [hzd, div_lt_iff₀ hn0]
        have h1 := hseg _ (hzmem i (by omega))
        have h2 : 0 < 1 + ‖x‖ := by positivity
        calc dist x y ≤ R * (1 + ‖x‖) := hxy
          _ < κ * n / 2 * (1 + ‖x‖) := mul_lt_mul_of_pos_right (by linarith) h2
          _ = κ * (1 + ‖x‖) / 2 * n := by ring
          _ ≤ (1 + ‖z i‖) / 2 * n := by gcongr
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := step _ _ hlt
      have e : ∀ t : ℝ, C₀ ^ (i + 1) * t = C₀ * (C₀ ^ i * t) := fun t ↦ by ring
      have e' : ∀ t : ℝ, C₀ ^ (i + 1) * t = C₀ ^ i * (C₀ * t) := fun t ↦ by ring
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [e]; exact b1.trans (by gcongr)
      · rw [e']; exact a2.trans (by gcongr)
      · rw [e]; exact b3.trans (by gcongr)
      · rw [e']; exact a4.trans (by gcongr)
  have hzn : z n = y := by simp [hz, div_self hn0.ne']
  have := key n le_rfl
  rw [hzn] at this
  exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩

/-- Let an obstacle with centre `p` and radius at most `c ‖p‖ + b`, `c < 1`, contain `y`, and let
`z` be no farther from `p` than `y` is. Then `|p - y|` and `1 + ‖y‖` are at most multiples of
`1 + ‖p‖`, and `1 + ‖z‖` is at least a multiple of it. -/
theorem norm_bounds_of_radius_le {c b : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) (hb : 0 ≤ b) {p y z : Space d}
    (hz : dist p z ≤ dist p y) (hy : dist p y ≤ c * ‖p‖ + b) :
    dist p y ≤ (c + b) * (1 + ‖p‖) ∧ (1 - c) / (1 + b) * (1 + ‖p‖) ≤ 1 + ‖z‖ ∧
      1 + ‖y‖ ≤ (2 + b) * (1 + ‖p‖) := by
  have h1 : ‖p‖ ≤ ‖z‖ + dist p z := by
    rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' p z
  have h2 : ‖y‖ ≤ ‖p‖ + dist p y := by
    rw [dist_eq_norm']; exact norm_le_norm_add_norm_sub' y p
  have hp := norm_nonneg p
  have hzn := norm_nonneg z
  refine ⟨by nlinarith, ?_, by nlinarith⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

namespace AdmissibleInSpace

/-- The constants of `radius_le`, with their signs. -/
theorem exists_radius_le (h : AdmissibleInSpace φ ν) :
    ∃ c b : ℝ, 0 ≤ c ∧ c < 1 ∧ 0 ≤ b ∧ ∀ x, φ x ≤ c * ‖x‖ + b := by
  obtain ⟨c, hc, b, hb⟩ := h.radius_le
  refine ⟨max c 0, max b 0, le_max_right _ _, max_lt hc one_pos, le_max_right _ _, fun x ↦ ?_⟩
  exact (hb x).trans
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)) (le_max_left _ _))

/-- The values of `φ` and `ν` on a ball around the origin are bounded by those at the origin. -/
theorem exists_le_zero (h : AdmissibleInSpace φ ν) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space d, ‖x‖ ≤ r →
      φ x ≤ C * φ 0 ∧ φ 0 ≤ C * φ x ∧ ν x ≤ C * ν 0 ∧ ν 0 ≤ C * ν x := by
  obtain ⟨C, hC, hc⟩ := h.exists_comparable r one_pos
  refine ⟨C, hC, fun x hx ↦ hc 0 x (by simpa using hx) fun z _ ↦ by simp⟩

/-- `φ` and `ν` are comparable at the points of one cube, and at the centres of the obstacles that
meet the cube; these centres are not far from the cube. -/
theorem exists_comparable_hatSet (h : AdmissibleInSpace φ ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
      ∀ x ∈ cube (spaceCorner q) (3 ^ q.1),
      ∀ p ∈ hatSet univ φ (cube (spaceCorner q) (3 ^ q.1)) ∪ cube (spaceCorner q) (3 ^ q.1),
        φ p ≤ C * φ x ∧ φ x ≤ C * φ p ∧ ν p ≤ C * ν x ∧ ν x ≤ C * ν p ∧
          dist p x ≤ C * 3 ^ q.1 := by
  obtain ⟨c, b, hc0, hc, hb, hr⟩ := h.exists_radius_le
  have h1c : 0 < 1 - c := by linarith
  obtain ⟨C₁, hC₁, H₁⟩ := h.exists_comparable (c + b) (κ := (1 - c) / (1 + b))
    (div_pos h1c (by linarith))
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  obtain ⟨C₂, hC₂, H₂⟩ := h.exists_comparable (2 * √d) (κ := 1 / (2 * (1 + 3 / 2 * √d)))
    (by positivity)
  set D : ℝ := (c + b) * (1 + (3 / 2 * √d + b) / (1 - c)) + √d
  refine ⟨max (C₁ * C₂) D, lt_max_of_lt_left (mul_pos hC₁ hC₂), fun q x hx p hp ↦ ?_⟩
  set s : ℝ := 3 ^ q.1 with hs
  have hs1 : 1 ≤ s := one_le_pow₀ (by norm_num)
  obtain ⟨y, hy, hpy⟩ : ∃ y ∈ cube (spaceCorner q) s, dist p y ≤ c * ‖p‖ + b := by
    rcases hp with ⟨-, y, hy1, hy2⟩ | hp
    · rw [mem_closedBall, dist_comm] at hy1
      exact ⟨y, hy2, hy1.trans (hr p)⟩
    · exact ⟨p, hp, by simp only [dist_self]; positivity⟩
  have hxn := norm_bounds_of_mem_spaceCube hx
  have hyn := norm_bounds_of_mem_spaceCube hy
  rw [← hs] at hxn hyn
  have gz : ∀ z : Space d, dist p z ≤ dist p y →
      dist p y ≤ (c + b) * (1 + ‖p‖) ∧ (1 - c) / (1 + b) * (1 + ‖p‖) ≤ 1 + ‖z‖ ∧
        1 + ‖y‖ ≤ (2 + b) * (1 + ‖p‖) :=
    fun z hz ↦ norm_bounds_of_radius_le hc0 hc hb hz hpy
  obtain ⟨a1, a2, a3, a4⟩ := H₁ p y (gz y le_rfl).1 fun z hz ↦ by
    refine (gz z ?_).2.1
    have := dist_add_dist_of_mem_segment hz
    linarith [dist_nonneg (x := z) (y := y)]
  have hyx : dist y x ≤ √d * s := dist_le_of_mem_cube hy hx
  obtain ⟨b1, b2, b3, b4⟩ := H₂ y x (by nlinarith [norm_nonneg y]) fun z hz ↦ by
    have hz' : z ∈ cube (spaceCorner q) s := (convex_cube _ _).segment_subset hy hx hz
    have hzn := norm_bounds_of_mem_spaceCube hz'
    rw [← hs] at hzn
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have h1 : 1 + ‖y‖ ≤ s * (1 + 3 / 2 * √d) := by nlinarith [hyn.2]
    have h2 : s ≤ 2 * (1 + ‖z‖) := by linarith [hzn.1]
    calc 1 + ‖y‖ ≤ s * (1 + 3 / 2 * √d) := h1
      _ ≤ 2 * (1 + ‖z‖) * (1 + 3 / 2 * √d) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (1 + ‖z‖) * (2 * (1 + 3 / 2 * √d)) := by ring
  have chain : ∀ f : Space d → ℝ, (∀ z, 0 ≤ f z) → ∀ u v w (A B : ℝ), 0 ≤ A →
      A * B = C₁ * C₂ → f u ≤ A * f v → f v ≤ B * f w → f u ≤ max (C₁ * C₂) D * f w := by
    intro f hf u v w A B hA hAB h1 h2
    calc f u ≤ A * f v := h1
      _ ≤ A * (B * f w) := mul_le_mul_of_nonneg_left h2 hA
      _ = C₁ * C₂ * f w := by rw [← mul_assoc, hAB]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (hf w)
  have hφ := fun z ↦ (h.radius_pos z).le
  have hν := h.intensity_nonneg
  have h21 : C₂ * C₁ = C₁ * C₂ := mul_comm _ _
  refine ⟨chain φ hφ p y x _ _ hC₁.le rfl a2 b2, chain φ hφ x y p _ _ hC₂.le h21 b1 a1,
    chain ν hν p y x _ _ hC₁.le rfl a4 b4, chain ν hν x y p _ _ hC₂.le h21 b3 a3, ?_⟩
  have hp' : ‖p‖ ≤ (3 / 2 * √d + b) * s / (1 - c) := by
    rw [le_div_iff₀ h1c]
    have : ‖p‖ ≤ ‖y‖ + dist p y := by
      rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' p y
    nlinarith [hyn.2]
  have h1p : 1 + ‖p‖ ≤ (1 + (3 / 2 * √d + b) / (1 - c)) * s := by
    rw [add_mul, one_mul, div_mul_eq_mul_div]; exact add_le_add hs1 hp'
  calc dist p x ≤ dist p y + dist y x := dist_triangle _ _ _
    _ ≤ (c + b) * ((1 + (3 / 2 * √d + b) / (1 - c)) * s) + √d * s :=
        add_le_add ((gz y le_rfl).1.trans
          (mul_le_mul_of_nonneg_left h1p (add_nonneg hc0 hb))) hyx
    _ = D * s := by ring
    _ ≤ max (C₁ * C₂) D * s := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- `exists_comparable_hatSet` with a constant which is at least `1`. -/
theorem exists_one_le_comparable_hatSet (h : AdmissibleInSpace φ ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
      ∀ x ∈ cube (spaceCorner q) (3 ^ q.1),
      ∀ p ∈ hatSet univ φ (cube (spaceCorner q) (3 ^ q.1)) ∪ cube (spaceCorner q) (3 ^ q.1),
        φ p ≤ C * φ x ∧ φ x ≤ C * φ p ∧ ν p ≤ C * ν x ∧ ν x ≤ C * ν p ∧
          dist p x ≤ C * 3 ^ q.1 := by
  obtain ⟨C, -, hC⟩ := h.exists_comparable_hatSet
  refine ⟨max C 1, le_max_right _ _, fun q x hx p hp ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := hC q x hx p hp
  have hle : C ≤ max C 1 := le_max_left _ _
  exact ⟨a1.trans (mul_le_mul_of_nonneg_right hle (h.radius_pos x).le),
    a2.trans (mul_le_mul_of_nonneg_right hle (h.radius_pos p).le),
    a3.trans (mul_le_mul_of_nonneg_right hle (h.intensity_nonneg x)),
    a4.trans (mul_le_mul_of_nonneg_right hle (h.intensity_nonneg p)),
    a5.trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩

/-- The bound for `|x|² φ^(d-2) ν` at all points, in terms of the sides of the cubes. -/
theorem exists_mul_le (h : AdmissibleInSpace φ ν) :
    ∃ M : ℝ, 0 < M ∧ ∀ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
      ∀ x ∈ cube (spaceCorner q) (3 ^ q.1),
        ((3 : ℝ) ^ q.1) ^ 2 * φ x ^ (d - 2) * ν x ≤ M := by
  obtain ⟨K, hK⟩ := h.isBigO.bound
  obtain ⟨r, -, hr⟩ := (hasBasis_cobounded_norm (E := Space d)).eventually_iff.1 hK
  obtain ⟨C, hC, hc⟩ := h.exists_le_zero r
  set A : ℝ := (2 * r) ^ 2 * (C * φ 0) ^ (d - 2) * (C * ν 0)
  refine ⟨max (4 * K) A + 1, ?_, fun q x hx ↦ ?_⟩
  · have hA : 0 ≤ A := by
      have := (h.radius_pos 0).le
      have := h.intensity_nonneg 0
      positivity
    exact add_pos_of_nonneg_of_pos (hA.trans (le_max_right _ _)) one_pos
  have hx' := norm_bounds_of_mem_spaceCube hx
  have hs : (0 : ℝ) < 3 ^ q.1 := by positivity
  have h0 : 0 ≤ φ x ^ (d - 2) := pow_nonneg (h.radius_pos x).le _
  have h1 := h.intensity_nonneg x
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  rcases le_or_gt r ‖x‖ with hrx | hrx
  · refine le_trans ?_ (le_max_left _ _)
    have h2 := hr (show x ∈ {x | r ≤ ‖x‖} from hrx)
    simp only [norm_one, mul_one] at h2
    have h3 := (Real.le_norm_self _).trans h2
    calc ((3 : ℝ) ^ q.1) ^ 2 * φ x ^ (d - 2) * ν x
        ≤ (2 * ‖x‖) ^ 2 * φ x ^ (d - 2) * ν x := by
          gcongr
          linarith [hx'.1]
      _ = 4 * (‖x‖ ^ 2 * φ x ^ (d - 2) * ν x) := by ring
      _ ≤ 4 * K := by linarith
  · refine le_trans ?_ (le_max_right _ _)
    obtain ⟨a, -, b, -⟩ := hc x hrx.le
    have h2 : (3 : ℝ) ^ q.1 ≤ 2 * r := by linarith [hx'.1]
    have h3 : 0 ≤ C * φ 0 := mul_nonneg hC.le (h.radius_pos 0).le
    have h4 : φ x ^ (d - 2) ≤ (C * φ 0) ^ (d - 2) := by
      gcongr
      exact (h.radius_pos x).le
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hs.le h2 2) h4 h0 (sq_nonneg _)) b h1
      (mul_nonneg (sq_nonneg _) (pow_nonneg h3 _))

/-- The mean measure is finite on compact sets. -/
theorem intensity_lt_top (h : AdmissibleInSpace φ ν) {K : Set (Space d)} (hc : IsCompact K) :
    intensity univ ν K < ∞ := by
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨C, -, hC⟩ := h.exists_le_zero r
  rw [intensity, Measure.restrict_univ, withDensity_apply _ hc.measurableSet]
  calc ∫⁻ x in K, ENNReal.ofReal (ν x) ≤ ∫⁻ _ in K, ENNReal.ofReal (C * ν 0) :=
        setLIntegral_mono measurable_const fun x hx ↦ ENNReal.ofReal_le_ofReal
          (hC x (mem_closedBall_zero_iff.1 (hr hx))).2.2.1
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.measure_lt_top

/-- The centres of the obstacles that meet a compact set lie in a compact set. -/
theorem exists_hatSet_subset (h : AdmissibleInSpace φ ν) {Q : Set (Space d)}
    (hc : IsCompact Q) : ∃ K : Set (Space d), IsCompact K ∧ hatSet univ φ Q ⊆ K := by
  obtain ⟨c, b, -, hc1, -, hr⟩ := h.exists_radius_le
  obtain ⟨r, hQr⟩ := hc.isBounded.subset_closedBall 0
  refine ⟨closedBall 0 ((r + b) / (1 - c)), isCompact_closedBall _ _, ?_⟩
  rintro p ⟨-, y, hy1, hy2⟩
  rw [mem_closedBall, dist_comm] at hy1
  have h1 : ‖p‖ ≤ ‖y‖ + dist p y := by
    rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' p y
  have h2 := mem_closedBall_zero_iff.1 (hQr hy2)
  rw [mem_closedBall_zero_iff, le_div_iff₀ (by linarith)]
  nlinarith [hy1.trans (hr p)]

/-- The sets `Q̂` of the cubes have bounded overlap. -/
theorem exists_encard_hatSet_le (h : AdmissibleInSpace φ ν) :
    ∃ n : ℕ, ∀ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
      {q' : ℕ × {m : Fin d → Fin 3 // m ≠ 1} |
        (hatSet univ φ (cube (spaceCorner q') (3 ^ q'.1)) ∩
          hatSet univ φ (cube (spaceCorner q) (3 ^ q.1))).Nonempty}.encard ≤ n := by
  obtain ⟨c, b, hc0, hc, hb, hr⟩ := h.exists_radius_le
  have h1c : 0 < 1 - c := by linarith
  set κ : ℝ := (1 - c) / (1 + b)
  have hκ : 0 < κ := div_pos h1c (by linarith)
  set B : ℝ := 2 * ((2 + b) / κ) * (1 + 3 / 2 * √d) with hBdef
  have hB : 0 < B := by
    have : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
    positivity
  obtain ⟨n, hn⟩ := exists_encard_side_le d B⁻¹ B (inv_pos.2 hB)
  have key : ∀ (q q' : ℕ × {m : Fin d → Fin 3 // m ≠ 1}),
      (hatSet univ φ (cube (spaceCorner q') (3 ^ q'.1)) ∩
        hatSet univ φ (cube (spaceCorner q) (3 ^ q.1))).Nonempty →
      (3 : ℝ) ^ q'.1 ≤ B * 3 ^ q.1 := by
    rintro q q' ⟨p, ⟨-, y', hy'1, hy'2⟩, -, y, hy1, hy2⟩
    rw [mem_closedBall, dist_comm] at hy'1 hy1
    have g := norm_bounds_of_radius_le hc0 hc hb (le_refl (dist p y)) (hy1.trans (hr p))
    have g' := norm_bounds_of_radius_le hc0 hc hb (le_refl (dist p y')) (hy'1.trans (hr p))
    have hyn := norm_bounds_of_mem_spaceCube hy2
    have hy'n := norm_bounds_of_mem_spaceCube hy'2
    have hs1 : (1 : ℝ) ≤ 3 ^ q.1 := one_le_pow₀ (by norm_num)
    have h1 : 1 + ‖p‖ ≤ (1 + ‖y‖) / κ := by
      rw [le_div_iff₀ hκ, mul_comm]; exact g.2.1
    have h2 : 1 + ‖y‖ ≤ 3 ^ q.1 * (1 + 3 / 2 * √d) := by nlinarith [hyn.2]
    calc (3 : ℝ) ^ q'.1 ≤ 2 * (1 + ‖y'‖) := by linarith [hy'n.1]
      _ ≤ 2 * ((2 + b) * ((3 ^ q.1 * (1 + 3 / 2 * √d)) / κ)) := by
          have h3 : 1 + ‖p‖ ≤ (3 ^ q.1 * (1 + 3 / 2 * √d)) / κ :=
            h1.trans (div_le_div_of_nonneg_right h2 hκ.le)
          exact mul_le_mul_of_nonneg_left (g'.2.2.trans
            (mul_le_mul_of_nonneg_left h3 (by linarith))) zero_le_two
      _ = B * 3 ^ q.1 := by rw [hBdef]; ring
  refine ⟨n, fun q ↦ ?_⟩
  refine (encard_le_encard fun q' hq' ↦ ?_).trans (hn (3 ^ q.1) (by positivity))
  refine ⟨?_, key q q' hq'⟩
  rw [inv_mul_le_iff₀ hB]
  exact key q' q (by rwa [inter_comm])

/-- The archipelago of a regular realisation is closed. -/
theorem isClosed_archipelago (h : AdmissibleInSpace φ ν) {ξ : Measure (Space d)}
    (hξ : IsRegularIn univ ξ) : IsClosed (archipelago univ φ ξ) := by
  have e : archipelago univ φ ξ =
      ⋃ p : {p : Space d // ξ {p} ≠ 0}, closedBall (p : Space d) (φ p) := by
    ext x
    simp only [archipelago, mem_univ, true_and, mem_iUnion, Subtype.exists, mem_ofPred_eq]
  rw [e]
  refine LocallyFinite.isClosed_iUnion (fun x ↦ ?_) fun _ ↦ isClosed_closedBall
  obtain ⟨K, hK, hsub⟩ := h.exists_hatSet_subset (isCompact_closedBall x 1)
  refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩
  refine ((hξ.finite_atoms K (subset_univ _) hK).preimage
    (f := Subtype.val) Subtype.val_injective.injOn).subset fun p hp ↦ ?_
  exact ⟨hsub ⟨mem_univ _, hp⟩, p.property⟩

/-- The capacities `cap (A_𝒫 ∩ Q)` of compact sets are random variables. -/
theorem aemeasurable_capacity (h : AdmissibleInSpace φ ν) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Space d)}
    (hN : IsPoissonProcess P N (intensity univ ν)) {Q : Set (Space d)} (hQ : IsCompact Q) :
    AEMeasurable (fun ω ↦ capacity (archipelago univ φ (N ω) ∩ Q)) P := by
  have := sigmaFinite_intensity (univ : Set (Space d)) ν
  obtain ⟨K, hK, hQK⟩ := h.exists_hatSet_subset hQ
  refine ⟨fun ω ↦ capFunctional univ φ Q (N ω),
    (measurable_capFunctional MeasurableSet.univ h.measurable_radius hQ).comp hN.1, ?_⟩
  filter_upwards [hN.ae_isRegularIn isOpen_univ fun K _ hc ↦ h.intensity_lt_top hc] with ω hω
  exact (capFunctional_eq_capacity MeasurableSet.univ h.measurable_radius hQ hK (subset_univ _)
    hQK hω).symm

end AdmissibleInSpace

end PD
