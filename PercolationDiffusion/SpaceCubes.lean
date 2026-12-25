/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Whitney

/-!
# The cubes of Section 5

The cubes `cube (spaceCorner q) (3 ^ q.1)` of Section 5 of Carroll, O'Donovan and Ortega-Cerdà,
*On Lundh's percolation diffusion*, pp. 1996–1997. Together with the central cube of side `1` they
cover the space, their interiors are disjoint, so that integrals outside the central cube are sums
over them, and on each of them (and on its neighbourhood `fatCube`) the norm is comparable with the
side. Blueprint: `blueprint/M11_Space.md`, first paragraph.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {x : Space d} {q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}}

/-- The central cube, of side `1`. -/
def centralCube (d : ℕ) : Set (Space d) := cube (WithLp.toLp 2 fun _ ↦ (-(1 / 2) : ℝ)) 1

/-! ### Coordinates -/

private lemma spaceCorner_apply (i : Fin d) :
    spaceCorner q i = (3 : ℝ) ^ q.1 * (((q.2.val i : ℕ) : ℝ) - 3 / 2) := rfl

private lemma mem_centralCube_iff : x ∈ centralCube d ↔ ∀ i, |x i| ≤ 1 / 2 := by
  refine forall_congr' fun i ↦ ?_
  rw [abs_le]
  change -(1 / 2) ≤ x i ∧ x i ≤ -(1 / 2) + 1 ↔ _
  norm_num

/-- Every index has a coordinate of the middle that is not the central one. -/
private lemma exists_ne_one (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}) :
    ∃ i, (q.2.val i : ℕ) = 0 ∨ (q.2.val i : ℕ) = 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 q.2.property
  refine ⟨i, ?_⟩
  have h1 : (q.2.val i : ℕ) ≠ 1 := fun h ↦ hi (Fin.ext h)
  omega

private lemma abs_le_of_mem_spaceCube (hx : x ∈ cube (spaceCorner q) (3 ^ q.1)) (i : Fin d) :
    |x i| ≤ 3 / 2 * 3 ^ q.1 := by
  have h := hx i
  rw [spaceCorner_apply] at h
  have : (0 : ℝ) ≤ ((q.2.val i : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : ((q.2.val i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (q.2.val i).isLt
  have : (0 : ℝ) < 3 ^ q.1 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2]

private lemma exists_le_abs_of_mem_spaceCube (hx : x ∈ cube (spaceCorner q) (3 ^ q.1)) :
    ∃ i, (3 : ℝ) ^ q.1 / 2 ≤ |x i| := by
  obtain ⟨i, hi⟩ := exists_ne_one q
  refine ⟨i, ?_⟩
  have h := hx i
  rw [spaceCorner_apply] at h
  rcases hi with hi | hi <;> rw [hi] at h <;> push_cast at h
  · exact le_trans (by linarith [h.2]) (neg_le_abs _)
  · exact le_trans (by linarith [h.1]) (le_abs_self _)

private lemma abs_lt_of_mem_interior (hx : x ∈ interior (cube (spaceCorner q) (3 ^ q.1)))
    (i : Fin d) : |x i| < 3 / 2 * 3 ^ q.1 := by
  rw [interior_cube] at hx
  have h := hx i
  rw [spaceCorner_apply] at h
  have : (0 : ℝ) ≤ ((q.2.val i : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : ((q.2.val i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (q.2.val i).isLt
  have : (0 : ℝ) < 3 ^ q.1 := by positivity
  rw [abs_lt]
  constructor <;> nlinarith [h.1, h.2]

private lemma exists_lt_abs_of_mem_interior
    (hx : x ∈ interior (cube (spaceCorner q) (3 ^ q.1))) : ∃ i, (3 : ℝ) ^ q.1 / 2 < |x i| := by
  obtain ⟨i, hi⟩ := exists_ne_one q
  refine ⟨i, ?_⟩
  rw [interior_cube] at hx
  have h := hx i
  rw [spaceCorner_apply] at h
  rcases hi with hi | hi <;> rw [hi] at h <;> push_cast at h
  · exact lt_of_lt_of_le (by linarith [h.2]) (neg_le_abs _)
  · exact lt_of_lt_of_le (by linarith [h.1]) (le_abs_self _)

/-- The interiors of the cubes of Section 5 are disjoint. -/
private lemma disjoint_interior_spaceCube {q q' : ℕ × {m : Fin d → Fin 3 // m ≠ 1}}
    (h : q ≠ q') : Disjoint (interior (cube (spaceCorner q) (3 ^ q.1)))
      (interior (cube (spaceCorner q') (3 ^ q'.1))) := by
  wlog hle : q.1 ≤ q'.1 generalizing q q'
  · exact (this h.symm (le_of_not_ge hle)).symm
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  rcases hle.eq_or_lt with heq | hlt
  · have hm : q.2.val ≠ q'.2.val := fun hm ↦ h (Prod.ext heq (Subtype.ext hm))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hm
    rw [interior_cube] at hx hx'
    have h1 := hx i
    have h2 := hx' i
    rw [spaceCorner_apply, ← heq] at h2
    rw [spaceCorner_apply] at h1
    have : (0 : ℝ) < 3 ^ q.1 := by positivity
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hi) with hlt | hlt
    · have : ((q.2.val i : ℕ) : ℝ) + 1 ≤ ((q'.2.val i : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith [h1.2, h2.1]
    · have : ((q'.2.val i : ℕ) : ℝ) + 1 ≤ ((q.2.val i : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith [h1.1, h2.2]
  · obtain ⟨i, hi⟩ := exists_lt_abs_of_mem_interior hx'
    have h1 := abs_lt_of_mem_interior hx i
    have h2 : (3 : ℝ) ^ (q.1 + 1) ≤ 3 ^ q'.1 := pow_le_pow_right₀ (by norm_num) hlt
    rw [pow_succ] at h2
    linarith

/-- The central cube and the other cubes have disjoint interiors. -/
private lemma disjoint_interior_centralCube (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}) :
    Disjoint (interior (cube (spaceCorner q) (3 ^ q.1))) (interior (centralCube d)) := by
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  obtain ⟨i, hi⟩ := exists_lt_abs_of_mem_interior hx
  rw [centralCube, interior_cube] at hx'
  have h : -(1 / 2) < x i ∧ x i < -(1 / 2) + 1 := hx' i
  have h1 : |x i| < 1 / 2 := abs_lt.2 ⟨h.1, by linarith [h.2]⟩
  have h2 : (1 : ℝ) ≤ 3 ^ q.1 := one_le_pow₀ (by norm_num)
  linarith

/-- On the cube with side `3^j` the norm is comparable with `3^j`. -/
theorem norm_bounds_of_mem_spaceCube (hx : x ∈ cube (spaceCorner q) (3 ^ q.1)) :
    (3 : ℝ) ^ q.1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 / 2 * √d * 3 ^ q.1 := by
  have : (0 : ℝ) < 3 ^ q.1 := by positivity
  constructor
  · obtain ⟨i, hi⟩ := exists_le_abs_of_mem_spaceCube hx
    exact hi.trans (PiLp.norm_apply_le x i)
  · have := dist_le_sqrt_mul_of_forall_abs_le (x := x) (y := 0) (r := 3 / 2 * 3 ^ q.1)
      (by positivity) fun i ↦ by simpa using abs_le_of_mem_spaceCube hx i
    rw [dist_zero_right] at this
    exact this.trans_eq (by ring)

/-- On the fat cube with side `3^j` the norm is comparable with `3^j`. -/
theorem norm_bounds_of_mem_fatCube (hx : x ∈ fatCube (spaceCorner q) (3 ^ q.1)) :
    (3 : ℝ) ^ q.1 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * √d * 3 ^ q.1 := by
  have : (0 : ℝ) < 3 ^ q.1 := by positivity
  rw [fatCube, (isCompact_cube _ _).cthickening_eq_biUnion_closedBall (by positivity)] at hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
  rw [mem_closedBall] at hxy
  obtain ⟨h1, h2⟩ := norm_bounds_of_mem_spaceCube hy
  have hd : d ≠ 0 := by
    rintro rfl
    exact q.2.property (Subsingleton.elim _ _)
  have hsd : 1 ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd)
  have h4 := norm_sub_norm_le y x
  have h5 := norm_sub_norm_le x y
  rw [← dist_eq_norm, dist_comm] at h4
  rw [← dist_eq_norm] at h5
  have h6 : (1 : ℝ) * 3 ^ q.1 ≤ √d * 3 ^ q.1 := mul_le_mul_of_nonneg_right hsd (by positivity)
  constructor <;> linarith

/-- For given positive constants, a bounded number of the cubes have a side comparable with a given
number. -/
theorem exists_encard_side_le (d : ℕ) (c C : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, ∀ t : ℝ, 0 < t →
      {q : ℕ × {m : Fin d → Fin 3 // m ≠ 1} | c * t ≤ 3 ^ q.1 ∧ (3 : ℝ) ^ q.1 ≤ C * t}.encard
        ≤ n := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (C / c) (by norm_num : (1 : ℝ) < 3)
  refine ⟨(K + 1) * Fintype.card {m : Fin d → Fin 3 // m ≠ 1}, fun t ht ↦ ?_⟩
  set S := {q : ℕ × {m : Fin d → Fin 3 // m ≠ 1} | c * t ≤ 3 ^ q.1 ∧ (3 : ℝ) ^ q.1 ≤ C * t}
  rcases S.eq_empty_or_nonempty with h | ⟨q₀, hq₀⟩
  · simp [h]
  have hex : ∃ j : ℕ, c * t ≤ 3 ^ j := ⟨q₀.1, hq₀.1⟩
  set j₀ := Nat.find hex
  have hj₀ : c * t ≤ 3 ^ j₀ := Nat.find_spec hex
  have hsub : S ⊆ (Finset.Icc j₀ (j₀ + K) ×ˢ Finset.univ :
      Finset (ℕ × {m : Fin d → Fin 3 // m ≠ 1})) := by
    intro q hq
    rw [Finset.coe_product, mem_prod, Finset.coe_Icc, Finset.coe_univ]
    refine ⟨⟨Nat.find_min' hex hq.1, ?_⟩, mem_univ _⟩
    have hC : 0 < C := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hq.2) ht.le
    have h1 : (3 : ℝ) ^ q.1 < 3 ^ (j₀ + K) := by
      calc (3 : ℝ) ^ q.1 ≤ C * t := hq.2
        _ = C / c * (c * t) := by field_simp
        _ ≤ C / c * 3 ^ j₀ := mul_le_mul_of_nonneg_left hj₀ (div_pos hC hc).le
        _ < 3 ^ K * 3 ^ j₀ := mul_lt_mul_of_pos_right hK (by positivity)
        _ = 3 ^ (j₀ + K) := by rw [pow_add, mul_comm]
    exact ((pow_lt_pow_iff_right₀ (by norm_num)).1 h1).le
  refine (encard_le_encard hsub).trans_eq ?_
  rw [encard_coe_eq_coe_finsetCard, Finset.card_product, Nat.card_Icc, Finset.card_univ,
    add_assoc, Nat.add_sub_cancel_left]

/-- The cubes and the central cube cover the space. -/
theorem centralCube_union_iUnion :
    centralCube d ∪ ⋃ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}, cube (spaceCorner q) (3 ^ q.1) =
      univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  by_cases hx : x ∈ centralCube d
  · exact Or.inl hx
  refine Or.inr (mem_iUnion.2 ?_)
  have hex : ∃ j : ℕ, ∀ i, |x i| ≤ 3 ^ (j + 1) / 2 := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * ‖x‖) (by norm_num : (1 : ℝ) < 3)
    refine ⟨j, fun i ↦ ?_⟩
    have h1 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
    have h2 : (0 : ℝ) < 3 ^ j := by positivity
    rw [pow_succ]
    linarith
  set j := Nat.find hex
  have hup : ∀ i, |x i| ≤ 3 ^ (j + 1) / 2 := Nat.find_spec hex
  have : (0 : ℝ) < 3 ^ j := by positivity
  let m : Fin d → Fin 3 := fun i ↦
    if x i ≤ -(3 ^ j / 2) then 0 else if x i ≤ 3 ^ j / 2 then 1 else 2
  have hm : m ≠ 1 := by
    intro hm
    have hsmall (i : Fin d) : |x i| ≤ 3 ^ j / 2 := by
      have hi : m i = 1 := congrFun hm i
      simp only [m] at hi
      split_ifs at hi with h1 h2
      · exact absurd hi (by decide)
      · exact abs_le.2 ⟨(not_le.1 h1).le, h2⟩
      · exact absurd hi (by decide)
    rcases Nat.eq_zero_or_eq_succ_pred j with h0 | hs
    · refine hx (mem_centralCube_iff.2 fun i ↦ ?_)
      simpa [h0] using hsmall i
    · have hmin := Nat.find_min hex (m := j.pred) (by omega)
      refine hmin fun i ↦ ?_
      rw [← Nat.succ_eq_add_one, ← hs]
      exact hsmall i
  refine ⟨(j, ⟨m, hm⟩), fun i ↦ ?_⟩
  have hi := abs_le.1 (hup i)
  rw [pow_succ] at hi
  rw [spaceCorner_apply]
  dsimp only [m]
  split_ifs with h1 h2
  · norm_num only [Fin.val_zero, Nat.cast_zero]
    constructor <;> linarith [hi.1]
  · norm_num only [Fin.val_one, Nat.cast_one]
    constructor <;> linarith [not_le.1 h1]
  · norm_num only [Fin.val_two, Nat.cast_ofNat]
    constructor <;> linarith [not_le.1 h2, hi.2]

/-- Integrals outside the central cube are sums of integrals over the cubes. -/
theorem lintegral_compl_centralCube (f : Space d → ℝ≥0∞) :
    ∫⁻ x in (centralCube d)ᶜ, f x =
      ∑' q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
        ∫⁻ x in cube (spaceCorner q) (3 ^ q.1), f x := by
  have hcover : (centralCube d)ᶜ ⊆
      ⋃ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}, cube (spaceCorner q) (3 ^ q.1) := fun x hx ↦ by
    have h : x ∈ centralCube d ∪ ⋃ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
        cube (spaceCorner q) (3 ^ q.1) := by
      rw [centralCube_union_iUnion]; exact mem_univ x
    exact h.resolve_left hx
  have hnull : volume ((⋃ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
      cube (spaceCorner q) (3 ^ q.1)) \ (centralCube d)ᶜ) = 0 := by
    rw [Set.sdiff_compl, iUnion_inter]
    exact measure_iUnion_null fun q ↦
      aedisjoint_cube (disjoint_interior_centralCube q) .rfl
  have hae : (centralCube d)ᶜ =ᵐ[volume]
      ⋃ q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}, cube (spaceCorner q) (3 ^ q.1) :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hcover, measure_empty], hnull⟩
  rw [setLIntegral_congr hae]
  exact lintegral_iUnion₀ (fun q ↦ (isCompact_cube _ _).measurableSet.nullMeasurableSet)
    (fun q q' h ↦ aedisjoint_cube (disjoint_interior_spaceCube h) .rfl) f

end PD
