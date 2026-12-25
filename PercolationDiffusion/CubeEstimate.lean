/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.RandomCapacity
public import PercolationDiffusion.Whitney

/-!
# The expected capacity of the obstacles in a cube

The two halves of the proof of Lemma 3 of Carroll, O'Donovan and Ortega-Cerdà, *On Lundh's
percolation diffusion*, pp. 1993–1995, for a cube `Q` of side `s` and constants that bound the
variation of `φ` and `ν` near the cube. They are stated without the unit ball, so that they can be
used also in Section 5. The upper bound compares the capacity with the sum over the balls and takes
expectations. The lower bound divides `Q` into small cubes, takes a point of the process in each of
those that are occupied, and applies the property (18) to the balls around these points.
Blueprint: `blueprint/M08_LemmaThree.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology Pointwise

namespace PD

universe u

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Space d)}
  {D Q K : Set (Space d)} {φ ν : Space d → ℝ}

/-- **The upper bound of Lemma 3**: `𝔼 [cap (A_𝒫 ∩ Q)] ≤ ∫_{Q̂} φ^(d-2) dμ`. -/
theorem lintegral_capacity_le (hd : 3 ≤ d) (hD : IsOpen D) (hφ : Measurable φ)
    (hφ0 : ∀ p ∈ D, 0 ≤ φ p) {Λ : Measure (Space d)} [SigmaFinite Λ]
    (hN : IsPoissonProcess P N Λ) (hΛ : ∀ K ⊆ D, IsCompact K → Λ K < ∞) (hQ : IsCompact Q)
    (hK : IsCompact K) (hKD : K ⊆ D) (hQK : hatSet D φ Q ⊆ K) :
    ∫⁻ ω, capacity (archipelago D φ (N ω) ∩ Q) ∂P ≤
      ∫⁻ p in hatSet D φ Q, ENNReal.ofReal (φ p ^ (d - 2)) ∂Λ := by
  have hE : MeasurableSet (hatSet D φ Q) := measurableSet_hatSet hD.measurableSet hφ hQ
  have hf : Measurable fun p : Space d ↦ ENNReal.ofReal (φ p ^ (d - 2)) :=
    (hφ.pow_const _).ennreal_ofReal
  calc ∫⁻ ω, capacity (archipelago D φ (N ω) ∩ Q) ∂P
      ≤ ∫⁻ ω, ∫⁻ p, (hatSet D φ Q).indicator (fun p ↦ ENNReal.ofReal (φ p ^ (d - 2))) p
          ∂N ω ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hN.ae_isRegularIn hD hΛ] with ω hω
        rw [lintegral_indicator hE]
        exact capacity_archipelago_inter_le hd hφ0 hK hKD hQK hω
    _ = _ := by rw [hN.lintegral_lintegral (hf.indicator hE), lintegral_indicator hE]

/-- The corner of the subcube `Q''` with index `j` in the subdivision of `cube b s`. -/
private def subcubeCorner {n : ℕ} (b : Space d) (s : ℝ) (j : Fin d → Fin n) : Space d :=
  WithLp.toLp 2 fun i ↦ (b i + s / n * ((j i : ℝ) + 3 / 8) : ℝ)

/-- A ball of radius `ρ ≤ s / (4 n)` with centre in the subcube `Q''` lies in `cube b s`. -/
private theorem closedBall_subset_cube {n : ℕ} (hn : 0 < n) {b p : Space d} {s ρ : ℝ} (hs : 0 < s)
    {j : Fin d → Fin n} (hp : p ∈ cube (subcubeCorner b s j) (s / (4 * n)))
    (hρ : ρ ≤ s / (4 * n)) : closedBall p ρ ⊆ cube b s := by
  intro x hx i
  have hxi : |x i - p i| ≤ ρ := by
    have := (PiLp.norm_apply_le (x - p) i).trans (mem_closedBall_iff_norm.1 hx)
    simpa using this
  have hpi := hp i
  simp only [subcubeCorner] at hpi
  have h4 : s / (4 * n) = s / n / 4 := by ring
  have hjn : ((j i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (j i).isLt
  have hsn : 0 < s / n := div_pos hs (Nat.cast_pos.2 hn)
  have hmul : s / n * (((j i : ℕ) : ℝ) + 1) ≤ s :=
    (mul_le_mul_of_nonneg_left hjn hsn.le).trans_eq
      (div_mul_cancel₀ s (Nat.cast_ne_zero.2 hn.ne'))
  have h0 : 0 ≤ s / n * ((j i : ℕ) : ℝ) := mul_nonneg hsn.le (Nat.cast_nonneg _)
  rw [abs_le] at hxi
  constructor <;> linarith

/-- Points of different subcubes `Q''` are at distance at least `3 s / (4 n)`. -/
private theorem le_dist_of_mem_subcube {n : ℕ} (hn : 0 < n) {b p q : Space d} {s : ℝ} (hs : 0 < s)
    {j k : Fin d → Fin n} (hp : p ∈ cube (subcubeCorner b s j) (s / (4 * n)))
    (hq : q ∈ cube (subcubeCorner b s k) (s / (4 * n))) (hjk : j ≠ k) :
    3 * s / (4 * n) ≤ dist p q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hjk
  have hsn : 0 < s / n := div_pos hs (Nat.cast_pos.2 hn)
  have h4 : s / (4 * n) = s / n / 4 := by ring
  have h34 : 3 * s / (4 * n) = 3 * (s / n) / 4 := by ring
  have hpq : |p i - q i| ≤ dist p q := by
    rw [dist_eq_norm]
    simpa using PiLp.norm_apply_le (p - q) i
  refine le_trans ?_ hpq
  have hpi := hp i
  have hqi := hq i
  simp only [subcubeCorner] at hpi hqi
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h
  · have h' : ((j i : ℕ) : ℝ) + 1 ≤ (k i : ℕ) := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h' hsn.le
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · have h' : ((k i : ℕ) : ℝ) + 1 ≤ (j i : ℕ) := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h' hsn.le
    exact le_trans (by linarith) (le_abs_self _)

/-- The smallness conditions on `t = ρ / s` in the deterministic part of the lower bound. -/
private theorem small_radius (hd : 3 ≤ d) {n : ℕ} (hn : 0 < n) {t κ σ : ℝ} (ht : 0 < t)
    (hσ : 0 < σ) (h : (n : ℝ) ^ d * t ^ (d - 2) ≤ κ) (h1 : κ ≤ (1 / 4) ^ (d - 2))
    (h2 : κ ≤ σ / (4 * √d) ^ d) (h3 : κ ≤ (1 / √(σ * 2 ^ d)) ^ (d - 2)) :
    t ≤ 1 / (4 * n) ∧ σ ^ (-(1 / d : ℝ)) * t ^ (1 - 2 / d : ℝ) ≤ 1 / (4 * √d * n) ∧
      t ≤ 1 / √(σ * 2 ^ d) := by
  have hm : d - 2 ≠ 0 := by omega
  have hd0 : d ≠ 0 := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_le_pow_iff_left₀ ht.le (by positivity) hm]
    have h4 : (n : ℝ) ^ (d - 2) * t ^ (d - 2) ≤ (1 / 4) ^ (d - 2) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 (by omega)) (pow_nonneg ht.le _)).trans
        (h.trans h1)
    have e : (1 / (4 * (n : ℝ))) ^ (d - 2) = (1 / 4) ^ (d - 2) / (n : ℝ) ^ (d - 2) := by
      rw [← div_pow, div_div]
    rw [e, le_div_iff₀ (by positivity), mul_comm]
    exact h4
  · rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hd0,
      rpow_neg_inv_mul_rpow_one_sub_pow (by omega) hσ.le ht.le, div_pow, one_pow,
      mul_pow (4 * √(d : ℝ)), inv_mul_eq_div, div_le_iff₀ hσ]
    have h5 := h.trans h2
    rw [le_div_iff₀ (by positivity)] at h5
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    calc t ^ (d - 2) * ((4 * √(d : ℝ)) ^ d * (n : ℝ) ^ d)
        = (n : ℝ) ^ d * t ^ (d - 2) * (4 * √(d : ℝ)) ^ d := by ring
      _ ≤ σ := h5
  · rw [← pow_le_pow_iff_left₀ ht.le (by positivity) hm]
    exact (le_mul_of_one_le_left (pow_nonneg ht.le _) (one_le_pow₀ hn1)).trans (h.trans h3)

/-- The property (18) after a scaling: balls of the same radius `ρ` in a cube of side `s` whose
centres are far apart, on the scale `s`, have capacity at least `c ρ^(d-2)` times their number. -/
private theorem exists_mul_card_le_capacity_iUnion_ball (hd : 3 ≤ d) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (ι : Type) [Fintype ι] (p : ι → Space d) (b : Space d) (s ρ r : ℝ),
      0 < s → 0 < ρ → (∀ j, closedBall (p j) ρ ⊆ cube b s) →
      ρ / s ≤ 1 / √(volume.real (ball (0 : Space d) 1) * 2 ^ d) →
      volume.real (ball (0 : Space d) 1) ^ (-(1 / d : ℝ)) * (ρ / s) ^ (1 - 2 / d : ℝ) ≤ r →
      Pairwise (fun j k ↦ 2 * (√d * s) * r ≤ dist (p j) (p k)) →
      c * ENNReal.ofReal (ρ ^ (d - 2)) * Fintype.card ι ≤ capacity (⋃ j, ball (p j) ρ) := by
  obtain ⟨c, hc, h18⟩ := exists_mul_tsum_le_capacity_iUnion_ball hd
  refine ⟨c, hc, fun ι _ p b s ρ r hs hρ hball h3 h2 hsep ↦ ?_⟩
  set σ := volume.real (ball (0 : Space d) 1)
  have hσ : 0 < σ := TauCeti.volume_real_unitBall_pos d
  have hd0 : d ≠ 0 := by omega
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd0)
  have hsd1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast Nat.pos_of_ne_zero hd0)
  set α : ℝ := (√d * s)⁻¹ with hαdef
  have hα : 0 < α := inv_pos.2 (mul_pos hsd hs)
  have hαρ : α * ρ = ρ / s / √d := by
    rw [hαdef]
    field_simp
  have hαρt : α * ρ ≤ ρ / s := hαρ ▸ div_le_self (div_pos hρ hs).le hsd1
  have hαρ0 : 0 < α * ρ := mul_pos hα hρ
  let e := Fintype.equivFin ι
  set m := Fintype.card ι
  let y : ℕ → Space d := fun i ↦ if h : i < m then α • p (e.symm ⟨i, h⟩) else 0
  have hy (i : ℕ) (hi : i < m) : y i = α • p (e.symm ⟨i, hi⟩) := dite_eq_left hi
  have hsmul (q : Space d) : ball (α • q) (α * ρ) = α • ball q ρ := by
    rw [_root_.smul_ball hα.ne', Real.norm_of_nonneg hα.le]
  have h := h18 y (fun _ ↦ α * ρ) (Iio m) (α • cubeCenter b s) (fun _ _ ↦ hαρ0) ?_
    (fun _ _ ↦ hαρt.trans h3) ?_
  rotate_left
  · intro i hi
    rw [hy i hi, hsmul]
    rintro _ ⟨x, hx, rfl⟩
    have hxQ : x ∈ cube b s := hball _ (ball_subset_closedBall hx)
    have hcen : dist x (cubeCenter b s) ≤ √d * (s / 2) := by
      refine dist_le_sqrt_mul_of_forall_abs_le (by positivity) fun k ↦ ?_
      have hk : (cubeCenter b s) k = b k + s / 2 := rfl
      rw [hk, abs_le]
      constructor <;> linarith [(hxQ k).1, (hxQ k).2]
    rw [mem_ball, dist_smul₀, Real.norm_of_nonneg hα.le]
    refine (mul_le_mul_of_nonneg_left hcen hα.le).trans_lt ?_
    have : α * (√d * (s / 2)) = 1 / 2 := by
      rw [hαdef]
      field_simp
    rw [this]
    norm_num
  · intro i hi k hk hik
    have hr : σ ^ (-(1 / d : ℝ)) * (α * ρ) ^ (1 - 2 / d : ℝ) ≤ r := by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hαρ0.le hαρt ?_)
        (Real.rpow_nonneg hσ.le _)) h2
      rw [sub_nonneg, div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hd0)]
      exact_mod_cast (by omega : 2 ≤ d)
    refine ball_disjoint_ball ((add_le_add hr hr).trans ?_)
    have hne : e.symm ⟨i, hi⟩ ≠ e.symm ⟨k, hk⟩ := fun h ↦
      hik (Fin.mk.inj_iff.1 (e.symm.injective h))
    rw [hy i hi, hy k hk, dist_smul₀, Real.norm_of_nonneg hα.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hsep hne) hα.le)
    rw [hαdef]
    field_simp
    ring
  have hUy : ⋃ i ∈ Iio m, ball (y i) (α * ρ) = α • ⋃ j, ball (p j) ρ := by
    rw [smul_set_iUnion]
    apply subset_antisymm
    · refine iUnion₂_subset fun i hi ↦ ?_
      rw [hy i hi, hsmul]
      exact subset_iUnion (fun j : ι ↦ α • ball (p j) ρ) _
    · refine iUnion_subset fun j ↦ ?_
      refine subset_iUnion₂_of_subset (e j : ℕ) (e j).isLt ?_
      rw [hy _ (e j).isLt, hsmul]
      simp
  have hsum : ∑' i : Iio m, capacity (ball (y i) (α * ρ)) =
      m * ENNReal.ofReal ((α * ρ) ^ (d - 2)) := by
    simp_rw [capacity_ball hd hαρ0.le]
    rw [ENNReal.tsum_const, ENat.card_eq_coe_fintype_card]
    simp
  rw [hUy, hsum, capacity_smul hα, mul_pow, ENNReal.ofReal_mul (pow_nonneg hα.le _)] at h
  refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (α ^ (d - 2)))
    (ENNReal.ofReal_pos.2 (pow_pos hα _)).ne' ENNReal.ofReal_ne_top).1 (le_trans (le_of_eq ?_) h)
  ring

/-- The deterministic part of the lower bound. The cube `Q` of side `s` is divided into `n^d` cubes
of side `s / n`, and `Q''` runs over the concentric cubes of side `s / (4n)`. If all the balls with
centres in `Q` have radius at least `ρ`, and `ρ` is small in comparison with `s` and `n`, then the
capacity of the obstacles in `Q` is at least `c ρ^(d-2)` times the number of the cubes `Q''` that
contain a point of the realisation. -/
theorem exists_mul_card_le_capacity (hd : 3 ≤ d) :
    ∃ c κ : ℝ≥0, 0 < c ∧ 0 < κ ∧ ∀ (D : Set (Space d)) (φ : Space d → ℝ) (ξ : Measure (Space d))
      (b : Space d) (s ρ : ℝ) (n : ℕ), 0 < s → 0 < ρ → 0 < n → cube b s ⊆ D →
      (∀ p ∈ cube b s, ρ ≤ φ p) → (n : ℝ) ^ d * ρ ^ (d - 2) ≤ κ * s ^ (d - 2) →
      ∀ J : Finset (Fin d → Fin n),
        (∀ j ∈ J, ∃ p ∈ cube (WithLp.toLp 2 fun i ↦ (b i + s / n * ((j i : ℝ) + 3 / 8) : ℝ))
          (s / (4 * n)), ξ {p} ≠ 0) →
        c * ENNReal.ofReal (ρ ^ (d - 2)) * J.card ≤ capacity (archipelago D φ ξ ∩ cube b s) := by
  obtain ⟨c, hc, h18⟩ := exists_mul_card_le_capacity_iUnion_ball hd
  set σ := volume.real (ball (0 : Space d) 1)
  have hσ : 0 < σ := TauCeti.volume_real_unitBall_pos d
  set κ : ℝ := min (min ((1 / 4) ^ (d - 2)) (σ / (4 * √d) ^ d))
    ((1 / √(σ * 2 ^ d)) ^ (d - 2))
  have hκ : 0 < κ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨c, κ.toNNReal, hc, Real.toNNReal_pos.2 hκ, ?_⟩
  intro D φ ξ b s ρ n hs hρ hn hD hφ hsmall J hJ
  rw [Real.coe_toNNReal _ hκ.le] at hsmall
  have ht : (n : ℝ) ^ d * (ρ / s) ^ (d - 2) ≤ κ := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hs _)]
    exact hsmall
  obtain ⟨h1, h2, h3⟩ := small_radius hd hn (div_pos hρ hs) hσ ht
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    (min_le_right _ _)
  have hρs : ρ ≤ s / (4 * n) := by
    rw [div_le_iff₀ hs] at h1
    exact h1.trans_eq (by ring)
  -- the chosen atoms
  choose p hpQ hpξ using fun j : J ↦ hJ j.val j.property
  have hpQ' (j : J) : p j ∈ cube (subcubeCorner b s j.val) (s / (4 * n)) := hpQ j
  have hball (j : J) : closedBall (p j) ρ ⊆ cube b s :=
    closedBall_subset_cube hn hs (hpQ' j) hρs
  have hUsub : ⋃ j : J, ball (p j) ρ ⊆ archipelago D φ ξ ∩ cube b s := by
    refine iUnion_subset fun j x hx ↦ ?_
    have hpb : p j ∈ cube b s := hball j (mem_closedBall_self hρ.le)
    exact ⟨mem_archipelago_iff.2 ⟨p j, ⟨hD hpb, hpξ j⟩, closedBall_subset_closedBall (hφ _ hpb)
      (ball_subset_closedBall hx)⟩, hball j (ball_subset_closedBall hx)⟩
  have hsep : Pairwise fun j k : J ↦
      2 * (√d * s) * (1 / (4 * √d * n)) ≤ dist (p j) (p k) := by
    intro j k hjk
    have hdist := le_dist_of_mem_subcube hn hs (hpQ' j) (hpQ' k) (Subtype.coe_injective.ne hjk)
    have e1 : 2 * (√d * s) * (1 / (4 * √d * n)) = 2 * (s / (4 * n)) := by field_simp
    have e2 : 3 * s / (4 * n) = 3 * (s / (4 * n)) := by ring
    linarith [show 0 ≤ s / (4 * n) by positivity]
  have h := h18 J p b s ρ _ hs hρ hball h3 h2 hsep
  rw [Fintype.card_coe] at h
  exact h.trans (capacity_mono hUsub)

/-- The intensity of a measurable subset of `D` is the integral of the density. -/
private theorem intensity_apply_of_subset {E : Set (Space d)} (hE : MeasurableSet E)
    (hED : E ⊆ D) : intensity D ν E = ∫⁻ p in E, ENNReal.ofReal (ν p) := by
  rw [intensity, withDensity_apply _ hE, Measure.restrict_restrict hE, inter_eq_left.2 hED]

private theorem intensity_le_mul_volume {E : Set (Space d)} (hE : MeasurableSet E) (hED : E ⊆ D)
    {c : ℝ} (h : ∀ p ∈ E, ν p ≤ c) : intensity D ν E ≤ ENNReal.ofReal c * volume E := by
  rw [intensity_apply_of_subset hE hED, ← setLIntegral_const]
  exact setLIntegral_mono' hE fun p hp ↦ ENNReal.ofReal_le_ofReal (h p hp)

private theorem mul_volume_le_intensity {E : Set (Space d)} (hE : MeasurableSet E) (hED : E ⊆ D)
    {c : ℝ} (h : ∀ p ∈ E, c ≤ ν p) : ENNReal.ofReal c * volume E ≤ intensity D ν E := by
  rw [intensity_apply_of_subset hE hED, ← setLIntegral_const]
  exact setLIntegral_mono' hE fun p hp ↦ ENNReal.ofReal_le_ofReal (h p hp)

/-- The integer part of `X^(1/d)` is at least half of `X^(1/d)` if `X ≥ 1`. -/
private theorem exists_nat_pow_le_and_le_two_mul_pow {X : ℝ} (hX : 1 ≤ X) (hd : d ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ^ d ≤ X ∧ X ≤ (2 * n : ℝ) ^ d := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  set n := ⌊X ^ ((d : ℝ)⁻¹)⌋₊ with hndef
  have hn : 0 < n := Nat.floor_pos.2 (Real.one_le_rpow hX (by positivity))
  have h : X ^ ((d : ℝ)⁻¹) ≤ 2 * n := by
    have h1 := Nat.lt_floor_add_one (X ^ ((d : ℝ)⁻¹))
    rw [← hndef] at h1
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨n, hn, ?_, ?_⟩
  · exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hX0 _)) d).trans_eq
      (Real.rpow_inv_natCast_pow hX0 hd)
  · exact (Real.rpow_inv_natCast_pow hX0 hd).symm.trans_le
      (pow_le_pow_left₀ (Real.rpow_nonneg hX0 _) h d)

/-- The bound for the mean number of points of a small cube: `C ν₀ (s / (4n))^d` is bounded if the
number `n` of subdivisions is large in comparison with `s / ρ`. -/
private theorem mul_pow_div_le (hd : 3 ≤ d) {n : ℕ} (hn : 0 < n) {s ρ φ₀ ν₀ κ C M : ℝ}
    (hρ : 0 < ρ) (hρφ : ρ ≤ φ₀) (hν₀ : 0 ≤ ν₀) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hM0 : s ^ 2 * φ₀ ^ (d - 2) * ν₀ ≤ M) (hXn : κ * (s / ρ) ^ (d - 2) ≤ (2 * n : ℝ) ^ d) :
    C * ν₀ * (s / (4 * n)) ^ d ≤ C * M / κ := by
  have h1 : κ * s ^ (d - 2) ≤ (2 * n : ℝ) ^ d * ρ ^ (d - 2) := by
    have := mul_le_mul_of_nonneg_right hXn (pow_nonneg hρ.le (d - 2))
    rwa [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hρ.ne'] at this
  have h2 : κ * (s / (4 * n)) ^ d ≤ s ^ 2 * ρ ^ (d - 2) := by
    have hsd : s ^ d = s ^ 2 * s ^ (d - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have h4 : (2 * n : ℝ) ^ d ≤ (4 * n : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)) d
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), hsd]
    calc κ * (s ^ 2 * s ^ (d - 2)) = s ^ 2 * (κ * s ^ (d - 2)) := by ring
      _ ≤ s ^ 2 * ((4 * n : ℝ) ^ d * ρ ^ (d - 2)) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_right h4 (pow_nonneg hρ.le _))) (sq_nonneg s)
      _ = _ := by ring
  rw [le_div_iff₀ hκ]
  calc C * ν₀ * (s / (4 * n)) ^ d * κ = C * ν₀ * (κ * (s / (4 * n)) ^ d) := by ring
    _ ≤ C * ν₀ * (s ^ 2 * φ₀ ^ (d - 2)) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hρ.le hρφ _) (sq_nonneg s))) (mul_nonneg hC hν₀)
    _ = C * (s ^ 2 * φ₀ ^ (d - 2) * ν₀) := by ring
    _ ≤ C * M := mul_le_mul_of_nonneg_left hM0 hC

/-- A set whose mean number of points `u` satisfies `m ≤ u ≤ M` contains a point of the process with
probability at least `m / (1 + M)`. -/
private theorem ofReal_div_le_measure_apply_ne_zero {Λ : Measure (Space d)}
    (hN : IsPoissonProcess P N Λ) {E : Set (Space d)} (hE : MeasurableSet E) {m t M : ℝ}
    (ht : 0 ≤ t) (htM : t ≤ M) (hlow : ENNReal.ofReal m ≤ Λ E)
    (hup : Λ E ≤ ENNReal.ofReal t) :
    ENNReal.ofReal (m / (1 + M)) ≤ P {ω | N ω E ≠ 0} := by
  have htop : Λ E ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  rw [hN.measure_apply_ne_zero hE htop]
  refine ENNReal.ofReal_le_ofReal ?_
  set u := (Λ E).toReal
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have huM : u ≤ M := (ENNReal.toReal_le_of_le_ofReal ht hup).trans htM
  have hmu : m ≤ u := (ENNReal.ofReal_le_iff_le_toReal htop).1 hlow
  have hexp : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp u])
  calc m / (1 + M) ≤ u / (1 + u) := div_le_div₀ hu0 hmu (by positivity) (by linarith)
    _ = 1 - (1 + u)⁻¹ := by
        field_simp
        ring
    _ ≤ 1 - Real.exp (-u) := by linarith

/-- If a functional of regular realisations is at least `w` times the number of the sets `Eⱼ` that
contain a point, then its expectation is at least `w ∑ⱼ P(N Eⱼ ≠ 0)`. -/
private theorem mul_sum_measure_le_lintegral {Λ : Measure (Space d)} [SigmaFinite Λ]
    (hN : IsPoissonProcess P N Λ) (hD : IsOpen D) (hΛ : ∀ K ⊆ D, IsCompact K → Λ K < ∞)
    {ι : Type*} [Fintype ι] {E : ι → Set (Space d)} (hE : ∀ j, MeasurableSet (E j)) {w : ℝ≥0∞}
    {f : Measure (Space d) → ℝ≥0∞}
    (hf : ∀ ξ, IsRegularIn D ξ → ∀ J : Finset ι, (∀ j ∈ J, ∃ p ∈ E j, ξ {p} ≠ 0) →
      w * J.card ≤ f ξ) :
    w * ∑ j, P {ω | N ω (E j) ≠ 0} ≤ ∫⁻ ω, f (N ω) ∂P := by
  classical
  have hNm (j) : MeasurableSet {ω | N ω (E j) ≠ 0} :=
    ((Measure.measurable_coe (hE j)).comp hN.1) (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hsum : ∑ j, P {ω | N ω (E j) ≠ 0} =
      ∫⁻ ω, ∑ j, {ω | N ω (E j) ≠ 0}.indicator 1 ω ∂P := by
    rw [lintegral_finsetSum _ fun j _ ↦ measurable_one.indicator (hNm j)]
    simp_rw [lintegral_indicator_one (hNm _)]
  rw [hsum, ← lintegral_const_mul _
    (Finset.measurable_fun_sum _ fun j _ ↦ measurable_one.indicator (hNm j))]
  refine lintegral_mono_ae ?_
  filter_upwards [hN.ae_isRegularIn hD hΛ] with ω hω
  refine le_trans (le_of_eq ?_) (hf (N ω) hω {j | N ω (E j) ≠ 0} fun j hj ↦ ?_)
  · rw [Finset.card_filter, Nat.cast_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    by_cases hj : N ω (E j) = 0 <;> simp [hj]
  · by_contra! h
    exact (Finset.mem_filter.1 hj).2 (hω.apply_eq_zero _ (hE j) h)

/-- The factor `η` by which the radius of the small balls is reduced, so that at least one small
cube fits. -/
private theorem exists_radius_factor (hd : 3 ≤ d) {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ s φ₀ : ℝ, 0 < φ₀ → φ₀ ≤ B * s →
      1 ≤ κ * (s / (η * φ₀)) ^ (d - 2) := by
  have hm : d - 2 ≠ 0 := by omega
  set η : ℝ := min 1 (κ ^ (((d - 2 : ℕ) : ℝ)⁻¹) / B)
  have hη : 0 < η := lt_min one_pos (div_pos (Real.rpow_pos_of_pos hκ _) hB)
  have hηB : (η * B) ^ (d - 2) ≤ κ := by
    have h : η * B ≤ κ ^ (((d - 2 : ℕ) : ℝ)⁻¹) := (le_div_iff₀ hB).1 (min_le_right _ _)
    exact (pow_le_pow_left₀ (mul_nonneg hη.le hB.le) h _).trans_eq
      (Real.rpow_inv_natCast_pow hκ.le hm)
  refine ⟨η, hη, min_le_left _ _, fun s φ₀ hφ₀ hφB ↦ ?_⟩
  have hs : 0 < s := pos_of_mul_pos_right (hφ₀.trans_le hφB) hB.le
  have hρ : 0 < η * φ₀ := mul_pos hη hφ₀
  have h : η * φ₀ ≤ η * B * s := (mul_le_mul_of_nonneg_left hφB hη.le).trans_eq (by ring)
  have h' : (η * φ₀) ^ (d - 2) ≤ κ * s ^ (d - 2) := by
    refine (pow_le_pow_left₀ hρ.le h _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hηB (pow_nonneg hs.le _)
  rwa [div_pow, ← mul_div_assoc, one_le_div (pow_pos hρ _)]

/-- **The lower bound of Lemma 3.** The constant `c` depends only on the dimension, on the bound `C`
for the variation of `ν` in the cube, on the bound `B` for `φ / s` and on the bound `M` for
`s² φ^(d-2) ν`. (Formally there is one constant for each universe of sample spaces.) -/
theorem exists_mul_le_lintegral_capacity (hd : 3 ≤ d) (B C M : ℝ) (hB : 0 < B) (hC : 0 < C)
    (hM : 0 < M) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (D : Set (Space d)) (φ ν : Space d → ℝ) (b : Space d) (s φ₀ ν₀ : ℝ),
      IsOpen D → (∀ K ⊆ D, IsCompact K → intensity D ν K < ∞) →
      0 < s → cube b s ⊆ D → 0 < φ₀ → 0 ≤ ν₀ → φ₀ ≤ B * s → s ^ 2 * φ₀ ^ (d - 2) * ν₀ ≤ M →
      (∀ p ∈ cube b s, φ₀ ≤ φ p) → (∀ p ∈ cube b s, ν₀ ≤ ν p) → (∀ p ∈ cube b s, ν p ≤ C * ν₀) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure (Space d)),
        IsPoissonProcess P N (intensity D ν) →
        c * ENNReal.ofReal (φ₀ ^ (d - 2)) * intensity D ν (cube b s) ≤
          ∫⁻ ω, capacity (archipelago D φ (N ω) ∩ cube b s) ∂P := by
  obtain ⟨c₀, κ, hc₀, hκ, hdet⟩ := exists_mul_card_le_capacity hd
  have hd0 : d ≠ 0 := by omega
  have hκ' : (0 : ℝ) < κ := hκ
  obtain ⟨η, hη, hη1, hXle⟩ := exists_radius_factor hd hB hκ'
  set M' : ℝ := C * M / κ
  have hM' : 0 < M' := div_pos (mul_pos hC hM) hκ'
  set k : ℝ := η ^ (d - 2) / (4 ^ d * (1 + M') * C) with hkdef
  have hk : 0 < k := by positivity
  refine ⟨c₀ * k.toNNReal, mul_pos hc₀ (Real.toNNReal_pos.2 hk), ?_⟩
  intro D φ ν b s φ₀ ν₀ hD hfin hs hQD hφ₀ hν₀ hφB hM0 hφ hνl hνu Ω _ P N hN
  have hQm : MeasurableSet (cube b s) := (isCompact_cube b s).measurableSet
  have hQ : intensity D ν (cube b s) ≤ ENNReal.ofReal (C * ν₀ * s ^ d) := by
    refine (intensity_le_mul_volume hQm hQD hνu).trans_eq ?_
    rw [volume_cube hs.le, ← ENNReal.ofReal_mul (mul_nonneg hC.le hν₀)]
  -- the radius of the small balls and the number of subcubes
  set ρ := η * φ₀ with hρdef
  have hρ : 0 < ρ := mul_pos hη hφ₀
  have hρφ : ρ ≤ φ₀ := mul_le_of_le_one_left hφ₀.le hη1
  set X : ℝ := κ * (s / ρ) ^ (d - 2) with hXdef
  have hX : 1 ≤ X := hXle s φ₀ hφ₀ hφB
  obtain ⟨n, hn, hnX, hXn⟩ := exists_nat_pow_le_and_le_two_mul_pow hX hd0
  have hsmall : (n : ℝ) ^ d * ρ ^ (d - 2) ≤ κ * s ^ (d - 2) := by
    refine (mul_le_mul_of_nonneg_right hnX (pow_nonneg hρ.le _)).trans_eq ?_
    rw [hXdef, mul_assoc, ← mul_pow, div_mul_cancel₀ _ hρ.ne']
  set ℓ : ℝ := s / (4 * n) with hℓdef
  have hℓ : 0 < ℓ := by positivity
  let Q'' : (Fin d → Fin n) → Set (Space d) := fun j ↦ cube (subcubeCorner b s j) ℓ
  have hQ''m (j) : MeasurableSet (Q'' j) := (isCompact_cube _ _).measurableSet
  have hQ''Q (j) : Q'' j ⊆ cube b s := fun p hp ↦
    closedBall_subset_cube hn hs hp hℓ.le (mem_closedBall_self le_rfl)
  have hℓM : C * ν₀ * ℓ ^ d ≤ M' :=
    mul_pow_div_le hd hn hρ hρφ hν₀ hκ' hC.le hM0 hXn
  have hprob (j) : ENNReal.ofReal (ν₀ * ℓ ^ d / (1 + M')) ≤ P {ω | N ω (Q'' j) ≠ 0} := by
    refine ofReal_div_le_measure_apply_ne_zero hN (hQ''m j)
      (t := C * ν₀ * ℓ ^ d) (by positivity) hℓM ?_ ?_
    · refine le_of_eq_of_le ?_ (mul_volume_le_intensity (hQ''m j) ((hQ''Q j).trans hQD)
        fun p hp ↦ hνl p (hQ''Q j hp))
      rw [volume_cube hℓ.le, ← ENNReal.ofReal_mul hν₀]
    · refine (intensity_le_mul_volume (hQ''m j) ((hQ''Q j).trans hQD)
        fun p hp ↦ hνu p (hQ''Q j hp)).trans_eq ?_
      rw [volume_cube hℓ.le, ← ENNReal.ofReal_mul (mul_nonneg hC.le hν₀)]
  set w : ℝ≥0∞ := c₀ * ENNReal.ofReal (ρ ^ (d - 2)) with hwdef
  have := sigmaFinite_intensity D ν
  have hexpect : w * ∑ j, P {ω | N ω (Q'' j) ≠ 0} ≤
      ∫⁻ ω, capacity (archipelago D φ (N ω) ∩ cube b s) ∂P :=
    mul_sum_measure_le_lintegral hN hD hfin hQ''m
      (f := fun ξ ↦ capacity (archipelago D φ ξ ∩ cube b s)) fun ξ _ J hJ ↦
        hdet D φ ξ b s ρ n hs hρ hn hQD (fun p hp ↦ hρφ.trans (hφ p hp)) hsmall J hJ
  refine le_trans ?_ hexpect
  have hsumlow : ENNReal.ofReal ((n : ℝ) ^ d * (ν₀ * ℓ ^ d / (1 + M'))) ≤
      ∑ j, P {ω | N ω (Q'' j) ≠ 0} := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ ↦ hprob j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ← Nat.cast_pow, ENNReal.ofReal_natCast]
  refine le_trans ?_ (mul_le_mul_right hsumlow w)
  have hreal : k * φ₀ ^ (d - 2) * (C * ν₀ * s ^ d) =
      ρ ^ (d - 2) * ((n : ℝ) ^ d * (ν₀ * ℓ ^ d / (1 + M'))) := by
    have hnℓ : (n : ℝ) ^ d * ℓ ^ d = s ^ d / 4 ^ d := by
      rw [← mul_pow, ← div_pow, hℓdef]
      congr 1
      field_simp
    rw [show (n : ℝ) ^ d * (ν₀ * ℓ ^ d / (1 + M')) = ν₀ * ((n : ℝ) ^ d * ℓ ^ d) / (1 + M') by
      ring, hnℓ, hkdef, hρdef, mul_pow]
    field_simp
  calc ((c₀ * k.toNNReal : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (φ₀ ^ (d - 2)) *
        intensity D ν (cube b s)
      ≤ ((c₀ * k.toNNReal : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (φ₀ ^ (d - 2)) *
          ENNReal.ofReal (C * ν₀ * s ^ d) := mul_le_mul_right hQ _
    _ = c₀ * ENNReal.ofReal (k * φ₀ ^ (d - 2) * (C * ν₀ * s ^ d)) := by
        rw [ENNReal.ofReal_mul (p := k * φ₀ ^ (d - 2)) (by positivity),
          ENNReal.ofReal_mul (p := k) hk.le, ENNReal.coe_mul]
        simp only [ENNReal.ofReal]
        ring
    _ = w * ENNReal.ofReal ((n : ℝ) ^ d * (ν₀ * ℓ ^ d / (1 + M'))) := by
        rw [hreal, ENNReal.ofReal_mul (pow_nonneg hρ.le _), hwdef, mul_assoc]

end PD
