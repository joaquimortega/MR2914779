/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.CubeEstimate
public import PercolationDiffusion.Whitney

/-!
# Consequences of the assumptions (5), (6) and (7)

The radius function and the intensity are comparable on a Whitney cube and on the set `Q̂` of the
centres of the obstacles that meet it, the quantity in (7) is bounded in the whole ball, and the
archipelago of almost every realisation is relatively closed in the ball.
Blueprint: `blueprint/M08_LemmaThree.md`.

## Implementation notes

* The Harnack chain uses `max R 0` and `⌊2 max(R, 0)⌋ + 1` steps, so `R ≤ 0` needs no separate case.
* The comparison with the value at `0` on a smaller closed ball is one private lemma, used for the
  bound from (7) and for the finiteness of the intensity.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {φ ν : Space d → ℝ} {a : ℕ → Space d} {ℓ : ℕ → ℝ} {k : ℕ}

namespace Admissible

/-- A compact subset of the ball lies in a smaller closed ball. -/
private lemma exists_subset_closedBall {K : Set (Space d)} (hK : K ⊆ ball 0 1)
    (hc : IsCompact K) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ K ⊆ closedBall 0 r := by
  obtain ⟨r, hr, hKr⟩ := exists_pos_lt_subset_ball one_pos hc.isClosed hK
  exact ⟨r, hr.1.le, hr.2, hKr.trans ball_subset_closedBall⟩

/-- The constant of condition (6), in the form in which it is used. -/
theorem exists_radius_le (h : Admissible φ ν) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x ∈ ball (0 : Space d) 1, φ x ≤ c * (1 - ‖x‖) := by
  obtain ⟨c, hc1, hc⟩ := h.radius_le
  refine ⟨max c (1 / 2), by positivity, max_lt hc1 (by norm_num), fun x hx ↦ ?_⟩
  have hδ : 0 < 1 - ‖x‖ := sub_pos.2 (mem_ball_zero_iff.1 hx)
  rw [← div_le_iff₀ hδ]
  exact (hc x hx).trans (le_max_left _ _)

/-- Harnack chains: the values of `φ` and of `ν` are comparable at points of the ball whose distance
is at most `R` times their distances to the sphere. -/
theorem exists_comparable (h : Admissible φ ν) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ ball (0 : Space d) 1, ∀ y ∈ ball (0 : Space d) 1,
      dist x y ≤ R * (1 - ‖x‖) → dist x y ≤ R * (1 - ‖y‖) → φ y ≤ C * φ x ∧ ν y ≤ C * ν x := by
  obtain ⟨C₀, hC₀, hcomp⟩ := h.comparable
  set S : ℝ := max R 0
  have hS0 : 0 ≤ S := le_max_right _ _
  set N : ℕ := ⌊2 * S⌋₊ + 1 with hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hNS : 2 * S < N := by
    rw [hN, Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  refine ⟨C₀ ^ N, pow_pos (one_pos.trans hC₀) N, fun x hx y hy hxy hxy' ↦ ?_⟩
  rw [mem_ball_zero_iff] at hx hy
  set δ : ℝ := min (1 - ‖x‖) (1 - ‖y‖)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hdist : dist x y ≤ S * δ := by
    rw [mul_min_of_nonneg _ _ hS0]
    exact le_min
      (hxy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
      (hxy'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
  set z : ℕ → Space d := fun i ↦ x + ((i : ℝ) / N) • (y - x) with hz
  have hzδ (i : ℕ) (hi : i ≤ N) : ‖z i‖ ≤ 1 - δ := by
    have hmem : z i ∈ closedBall (0 : Space d) (1 - δ) := by
      refine (convex_closedBall _ _).add_smul_sub_mem ?_ ?_ ⟨by positivity, ?_⟩
      · rw [mem_closedBall_zero_iff]; linarith [min_le_left (1 - ‖x‖) (1 - ‖y‖)]
      · rw [mem_closedBall_zero_iff]; linarith [min_le_right (1 - ‖x‖) (1 - ‖y‖)]
      · rw [div_le_one hN0]; exact_mod_cast hi
    exact mem_closedBall_zero_iff.1 hmem
  have hzmem (i : ℕ) (hi : i ≤ N) : z i ∈ ball (0 : Space d) 1 := by
    rw [mem_ball_zero_iff]; linarith [hzδ i hi]
  have hstep (i : ℕ) (hi : i < N) : z (i + 1) ∈ ball (z i) ((1 - ‖z i‖) / 2) := by
    have h1 : z (i + 1) - z i = (1 / N : ℝ) • (y - x) := by
      simp only [hz, Nat.cast_add_one, add_div, add_smul]
      abel
    rw [mem_ball_iff_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
      dist_comm, one_div_mul_eq_div, div_lt_iff₀ hN0]
    have h2 := hzδ i hi.le
    nlinarith
  have key (i : ℕ) (hi : i ≤ N) : φ (z i) ≤ C₀ ^ i * φ x ∧ ν (z i) ≤ C₀ ^ i * ν x := by
    induction i with
    | zero => simp [hz]
    | succ i ih =>
      have hi' : i < N := hi
      obtain ⟨h1, h2⟩ := ih hi'.le
      obtain ⟨⟨_, h3⟩, _, h4⟩ := hcomp (z i) (hzmem i hi'.le) _ (hstep i hi')
      have hC : 0 ≤ C₀ := by linarith
      rw [pow_succ', mul_assoc, mul_assoc]
      exact ⟨h3.trans (mul_le_mul_of_nonneg_left h1 hC),
        h4.trans (mul_le_mul_of_nonneg_left h2 hC)⟩
  have hzN : z N = y := by
    simp only [hz, div_self hN0.ne', one_smul, add_sub_cancel]
  simpa only [hzN] using key N le_rfl

/-- On a smaller closed ball, `φ` and `ν` are bounded by multiples of their values at `0`. -/
private lemma exists_le_of_norm_le (h : Admissible φ ν) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space d, ‖x‖ ≤ r → φ x ≤ C * φ 0 ∧ ν x ≤ C * ν 0 := by
  obtain ⟨C, hC, hcomp⟩ := h.exists_comparable (r / (1 - r))
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hR : r / (1 - r) * (1 - r) = r := div_mul_cancel₀ _ h1r.ne'
  have hrR : r ≤ r / (1 - r) := by
    rw [le_div_iff₀ h1r]; nlinarith
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hx1 : x ∈ ball (0 : Space d) 1 := mem_ball_zero_iff.2 (hx.trans_lt hr1)
  refine hcomp 0 (mem_ball_self one_pos) x hx1 ?_ ?_
  · rw [dist_zero_left, norm_zero, sub_zero, mul_one]
    exact hx.trans hrR
  · rw [dist_zero_left]
    calc ‖x‖ ≤ r / (1 - r) * (1 - r) := by rw [hR]; exact hx
      _ ≤ r / (1 - r) * (1 - ‖x‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (hr0.trans hrR)

/-- Condition (7) gives a bound in the whole ball: `(1 - |x|)² φ(x)^(d-2) ν(x) ≤ M`. -/
theorem exists_mul_le (h : Admissible φ ν) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ ball (0 : Space d) 1, (1 - ‖x‖) ^ 2 * φ x ^ (d - 2) * ν x ≤ M := by
  obtain ⟨c, hc⟩ := h.isBigO.bound
  rw [eventually_comap] at hc
  obtain ⟨l, hl1, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hc
  set r : ℝ := max l 0
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr1 : r < 1 := max_lt hl1 one_pos
  obtain ⟨C, hC, hcomp⟩ := h.exists_le_of_norm_le hr0 hr1
  have h0 : (0 : Space d) ∈ ball (0 : Space d) 1 := mem_ball_self one_pos
  have hφ0 := h.radius_pos 0 h0
  have hν0 := h.intensity_nonneg 0 h0
  set B : ℝ := (C * φ 0) ^ (d - 2) * (C * ν 0)
  have hB : 0 ≤ B := by positivity
  refine ⟨|c| + B + 1, by positivity, fun x hx ↦ ?_⟩
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  have hδ : 0 < 1 - ‖x‖ := sub_pos.2 hx1
  have hφ := h.radius_pos x hx
  have hν := h.intensity_nonneg x hx
  rcases le_or_gt ‖x‖ r with hxr | hxr
  · obtain ⟨h1, h2⟩ := hcomp x hxr
    have hδ1 : (1 - ‖x‖) ^ 2 ≤ 1 := pow_le_one₀ hδ.le (by linarith [norm_nonneg x])
    have : (1 - ‖x‖) ^ 2 * φ x ^ (d - 2) * ν x ≤ 1 * (C * φ 0) ^ (d - 2) * (C * ν 0) := by
      gcongr
    rw [one_mul] at this
    linarith [abs_nonneg c]
  · have hb := hl ⟨(le_max_left _ _).trans_lt hxr, hx1⟩ x rfl
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      mul_one_div, le_div_iff₀ hδ] at hb
    have : (1 - ‖x‖) ^ 2 * φ x ^ (d - 2) * ν x = (1 - ‖x‖) * φ x ^ (d - 2) * ν x * (1 - ‖x‖) := by
      ring
    linarith [le_abs_self c]

/-- The mean measure is finite on the compact subsets of the ball. -/
theorem intensity_lt_top (h : Admissible φ ν) {K : Set (Space d)} (hK : K ⊆ ball 0 1)
    (hc : IsCompact K) : intensity (ball 0 1) ν K < ∞ := by
  obtain ⟨r, hr0, hr1, hKr⟩ := exists_subset_closedBall hK hc
  obtain ⟨C, -, hcomp⟩ := h.exists_le_of_norm_le hr0 hr1
  have hm := hc.measurableSet
  rw [intensity, withDensity_apply _ hm, Measure.restrict_restrict hm, inter_eq_left.2 hK]
  refine setLIntegral_lt_top_of_le_nnreal hc.measure_lt_top.ne
    ⟨(C * ν 0).toNNReal, fun x hx ↦ ?_⟩
  exact ENNReal.ofReal_le_ofReal (hcomp x (mem_closedBall_zero_iff.1 (hKr hx))).2

/-- The centres of the obstacles that meet a compact subset of the ball lie in a compact subset. -/
theorem exists_hatSet_subset (h : Admissible φ ν) {Q : Set (Space d)} (hQ : Q ⊆ ball 0 1)
    (hc : IsCompact Q) :
    ∃ K ⊆ ball (0 : Space d) 1, IsCompact K ∧ hatSet (ball 0 1) φ Q ⊆ K := by
  obtain ⟨c, hc0, -, hrad⟩ := h.exists_radius_le
  obtain ⟨r, -, hr1, hQr⟩ := exists_subset_closedBall hQ hc
  have h1 : 0 < (1 - r) / (1 + c) := div_pos (sub_pos.2 hr1) (by linarith)
  refine ⟨closedBall 0 (1 - (1 - r) / (1 + c)), closedBall_subset_ball (by linarith),
    isCompact_closedBall _ _, ?_⟩
  rintro p ⟨hp, q, hqp, hq⟩
  have hqr := mem_closedBall_zero_iff.1 (hQr hq)
  have hpq := (mem_closedBall.1 hqp).trans (hrad p hp)
  have h2 := norm_sub_norm_le p q
  rw [← dist_eq_norm, dist_comm] at h2
  have h3 : (1 - r) / (1 + c) ≤ 1 - ‖p‖ := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [mem_closedBall_zero_iff]
  linarith

/-- The archipelago of every realisation is contained in the ball. -/
theorem archipelago_subset (h : Admissible φ ν) (ξ : Measure (Space d)) :
    archipelago (ball 0 1) φ ξ ⊆ ball 0 1 := by
  obtain ⟨c, -, hc1, hrad⟩ := h.exists_radius_le
  refine iUnion₂_subset fun p hp x hx ↦ ?_
  have hp1 : ‖p‖ < 1 := mem_ball_zero_iff.1 hp.1
  have h1 := (mem_closedBall.1 hx).trans (hrad p hp.1)
  have h2 := norm_sub_norm_le x p
  rw [← dist_eq_norm] at h2
  have h3 : c * (1 - ‖p‖) < 1 * (1 - ‖p‖) := mul_lt_mul_of_pos_right hc1 (sub_pos.2 hp1)
  rw [mem_ball_zero_iff]
  linarith

/-- The set `Ω_𝒫 = 𝔹 \ A_𝒫` is open, for regular realisations. -/
theorem isOpen_diff_archipelago (h : Admissible φ ν) {ξ : Measure (Space d)}
    (hξ : IsRegularIn (ball 0 1) ξ) : IsOpen (ball 0 1 \ archipelago (ball 0 1) φ ξ) := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx.1
  set r : ℝ := (1 - ‖x‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hV : closedBall x r ⊆ ball 0 1 := by
    refine closedBall_subset_ball' ?_
    rw [dist_zero_right, hr]; linarith
  obtain ⟨K, hKb, hK, hVK⟩ := h.exists_hatSet_subset hV (isCompact_closedBall _ _)
  set F : Set (Space d) := ⋃ p ∈ {p ∈ K | ξ {p} ≠ 0}, closedBall p (φ p)
  have hF : IsClosed F :=
    (hξ.finite_atoms K hKb hK).isClosed_biUnion fun _ _ ↦ isClosed_closedBall
  have hxF : x ∉ F := by
    intro hxF
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxF
    exact hx.2 (mem_iUnion₂.2 ⟨p, ⟨hKb hp.1, hp.2⟩, hxp⟩)
  filter_upwards [ball_mem_nhds x hr0, hF.isOpen_compl.mem_nhds hxF] with y hy hyF
  refine ⟨hV (ball_subset_closedBall hy), fun hyA ↦ ?_⟩
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hyA
  have hpK : p ∈ K := hVK ⟨hp.1, y, hyp, ball_subset_closedBall hy⟩
  exact hyF (mem_iUnion₂.2 ⟨p, ⟨hpK, hp.2⟩, hyp⟩)

/-- The sets `Q̂` of the Whitney cubes have bounded overlap: each `Q̂ₖ` meets at most `n` of the
sets `Q̂ⱼ`. -/
theorem exists_encard_hatSet_le (h : Admissible φ ν) (hd : d ≠ 0) (hW : IsWhitney a ℓ) :
    ∃ n : ℕ, ∀ k, {j | (hatSet (ball 0 1) φ (cube (a j) (ℓ j)) ∩
      hatSet (ball 0 1) φ (cube (a k) (ℓ k))).Nonempty}.encard ≤ n := by
  obtain ⟨c, hc0, hc1, hrad⟩ := h.exists_radius_le
  have h1c : 0 < 1 - c := sub_pos.2 hc1
  obtain ⟨n, hn⟩ := IsWhitney.exists_encard_neighbours_le hd (2 * c / (1 - c))
  refine ⟨n, fun k ↦ (encard_le_encard ?_).trans (hn a ℓ hW k)⟩
  rintro j ⟨p, ⟨hp, x, hxp, hx⟩, _, y, hyp, hy⟩
  have hδ : 0 < 1 - ‖p‖ := sub_pos.2 (mem_ball_zero_iff.1 hp)
  have hxp' := (mem_closedBall.1 hxp).trans (hrad p hp)
  have hyp' := (mem_closedBall.1 hyp).trans (hrad p hp)
  have key {z : Space d} (hz : dist z p ≤ c * (1 - ‖p‖)) :
      2 * c * (1 - ‖p‖) ≤ 2 * c / (1 - c) * (1 - ‖z‖) := by
    have h2 := norm_sub_norm_le z p
    rw [← dist_eq_norm] at h2
    have h3 : (1 - c) * (1 - ‖p‖) ≤ 1 - ‖z‖ := by linarith
    calc 2 * c * (1 - ‖p‖) = 2 * c / (1 - c) * ((1 - c) * (1 - ‖p‖)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (div_nonneg (by linarith) h1c.le)
  have hxy : dist x y ≤ 2 * c * (1 - ‖p‖) := by
    have := dist_triangle_right x y p
    linarith
  exact ⟨x, hx, y, hy, hxy.trans (key hxp'), hxy.trans (key hyp')⟩

end Admissible

end PD
