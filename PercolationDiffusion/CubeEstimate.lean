/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.RandomCapacity

/-!
# The expected capacity of the obstacles in a cube

The two halves of the proof of Lemma 3, for a cube `Q` of side `s` and constants that bound the
variation of `φ` and `ν` near the cube. They are stated without the unit ball, so that they can be
used also in Section 5. Blueprint: `blueprint/M08_LemmaThree.md`.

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

private theorem isClosed_cube (a : Space d) (ℓ : ℝ) : IsClosed (cube a ℓ) := by
  have h : cube a ℓ = ⋂ i, (fun x : Space d ↦ x i) ⁻¹' Icc (a i) (a i + ℓ) := by
    ext x
    simp [cube]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

private theorem volume_cube (a : Space d) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    volume (cube a ℓ) = ENNReal.ofReal (ℓ ^ d) := by
  have h : cube a ℓ = WithLp.ofLp ⁻¹' Icc (fun i ↦ a i) fun i ↦ a i + ℓ := by
    ext x
    simp [cube, Pi.le_def, forall_and]
  rw [h, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [ENNReal.ofReal_pow hℓ]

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
  · rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hd0]
    have e1 : (σ ^ (-(1 / d : ℝ))) ^ d = σ⁻¹ := by
      rw [one_div, Real.rpow_neg hσ.le, inv_pow, Real.rpow_inv_natCast_pow hσ.le hd0]
    have e2 : (t ^ (1 - 2 / d : ℝ)) ^ d = t ^ (d - 2) := by
      have : (1 - 2 / d : ℝ) * d = ((d - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        field_simp
        norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, this, Real.rpow_natCast]
    rw [mul_pow, e1, e2, div_pow, one_pow, mul_pow (4 * √(d : ℝ)), inv_mul_eq_div,
      div_le_iff₀ hσ]
    have h5 := h.trans h2
    rw [le_div_iff₀ (by positivity)] at h5
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    calc t ^ (d - 2) * ((4 * √(d : ℝ)) ^ d * (n : ℝ) ^ d)
        = (n : ℝ) ^ d * t ^ (d - 2) * (4 * √(d : ℝ)) ^ d := by ring
      _ ≤ σ := h5
  · rw [← pow_le_pow_iff_left₀ ht.le (by positivity) hm]
    exact (le_mul_of_one_le_left (pow_nonneg ht.le _) (one_le_pow₀ hn1)).trans (h.trans h3)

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
  obtain ⟨c, hc, h18⟩ := exists_mul_tsum_le_capacity_iUnion_ball hd
  set σ := volume.real (ball (0 : Space d) 1)
  have hσ : 0 < σ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hd0 : d ≠ 0 := by omega
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd0)
  have hsd1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast Nat.pos_of_ne_zero hd0)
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
  set U := ⋃ j : J, ball (p j) ρ with hU
  have hUsub : U ⊆ archipelago D φ ξ ∩ cube b s := by
    refine iUnion_subset fun j x hx ↦ ?_
    have hpb : p j ∈ cube b s := hball j (mem_closedBall_self hρ.le)
    refine ⟨?_, hball j (ball_subset_closedBall hx)⟩
    simp only [archipelago, mem_iUnion, exists_prop]
    exact ⟨p j, ⟨hD hpb, hpξ j⟩, closedBall_subset_closedBall (hφ _ hpb)
      (ball_subset_closedBall hx)⟩
  refine le_trans ?_ (capacity_mono hUsub)
  -- scaling
  set α : ℝ := (√d * s)⁻¹ with hαdef
  have hα : 0 < α := inv_pos.2 (mul_pos hsd hs)
  have hαρ : α * ρ = ρ / s / √d := by
    rw [hαdef]
    field_simp
  have hαρt : α * ρ ≤ ρ / s := hαρ ▸ div_le_self (div_pos hρ hs).le hsd1
  have hαρ0 : 0 < α * ρ := mul_pos hα hρ
  let e := J.equivFin
  let y : ℕ → Space d := fun i ↦ if h : i < J.card then α • p (e.symm ⟨i, h⟩) else 0
  have hy (i : ℕ) (hi : i < J.card) : y i = α • p (e.symm ⟨i, hi⟩) := dite_eq_left hi
  let z : Space d := α • WithLp.toLp 2 fun i ↦ (b i + s / 2 : ℝ)
  have hsmul (q : Space d) : ball (α • q) (α * ρ) = α • ball q ρ := by
    rw [_root_.smul_ball hα.ne', Real.norm_of_nonneg hα.le]
  have h := h18 y (fun _ ↦ α * ρ) (Iio J.card) z (fun _ _ ↦ hαρ0) ?_
    (fun _ _ ↦ hαρt.trans h3) ?_
  rotate_left
  · intro i hi
    rw [hy i hi, hsmul]
    rintro _ ⟨x, hx, rfl⟩
    have hxQ : x ∈ cube b s := hball _ (ball_subset_closedBall hx)
    have hcen : ‖x - WithLp.toLp 2 fun i ↦ (b i + s / 2 : ℝ)‖ ≤ √d * (s / 2) := by
      have e : √d * (s / 2) = √(d * (s / 2) ^ 2) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
      rw [EuclideanSpace.norm_eq, e]
      refine Real.sqrt_le_sqrt ?_
      refine (Finset.sum_le_card_nsmul _ _ ((s / 2) ^ 2) fun k _ ↦ ?_).trans_eq (by simp)
      rw [Real.norm_eq_abs, sq_abs]
      refine sq_le_sq' ?_ ?_ <;>
      · simp only [PiLp.sub_apply]
        linarith [(hxQ k).1, (hxQ k).2]
    rw [mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hα.le]
    refine (mul_le_mul_of_nonneg_left hcen hα.le).trans_lt ?_
    have : α * (√d * (s / 2)) = 1 / 2 := by
      rw [hαdef]
      field_simp
    rw [this]
    norm_num
  · intro i hi k hk hik
    have hr : σ ^ (-(1 / d : ℝ)) * (α * ρ) ^ (1 - 2 / d : ℝ) ≤ 1 / (4 * √d * n) := by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hαρ0.le hαρt ?_)
        (Real.rpow_nonneg hσ.le _)) h2
      rw [sub_nonneg, div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hd0)]
      exact_mod_cast (by omega : 2 ≤ d)
    refine ball_disjoint_ball ((add_le_add hr hr).trans ?_)
    have hne : (e.symm ⟨i, hi⟩).val ≠ (e.symm ⟨k, hk⟩).val := fun h ↦
      hik (Fin.mk.inj_iff.1 (e.symm.injective (Subtype.ext h)))
    have hdist := le_dist_of_mem_subcube hn hs (hpQ' _) (hpQ' _) hne
    rw [hy i hi, hy k hk, dist_smul₀, Real.norm_of_nonneg hα.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdist hα.le)
    have e1 : α * (3 * s / (4 * n)) = 3 * (1 / (4 * √d * n)) := by
      rw [hαdef]
      field_simp
    have e0 : 0 ≤ 1 / (4 * √d * n) := by positivity
    linarith
  have hUy : ⋃ i ∈ Iio J.card, ball (y i) (α * ρ) = α • U := by
    rw [hU, smul_set_iUnion]
    apply subset_antisymm
    · refine iUnion₂_subset fun i hi ↦ ?_
      rw [hy i hi, hsmul]
      exact subset_iUnion (fun j : J ↦ α • ball (p j) ρ) _
    · refine iUnion_subset fun j ↦ ?_
      refine subset_iUnion₂_of_subset (e j : ℕ) (e j).isLt ?_
      rw [hy _ (e j).isLt, hsmul]
      simp
  have hsum : ∑' i : Iio J.card, capacity (ball (y i) (α * ρ)) =
      J.card * ENNReal.ofReal ((α * ρ) ^ (d - 2)) := by
    simp_rw [capacity_ball hd hαρ0.le]
    rw [ENNReal.tsum_const, ENat.card_eq_coe_fintype_card]
    simp
  rw [hUy, hsum, capacity_smul hα, mul_pow, ENNReal.ofReal_mul (pow_nonneg hα.le _)] at h
  refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (α ^ (d - 2)))
    (ENNReal.ofReal_pos.2 (pow_pos hα _)).ne' ENNReal.ofReal_ne_top).1 (le_trans (le_of_eq ?_) h)
  ring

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
  have hm : d - 2 ≠ 0 := by omega
  have hκ' : (0 : ℝ) < κ := hκ
  set η : ℝ := min 1 ((κ : ℝ) ^ (((d - 2 : ℕ) : ℝ)⁻¹) / B)
  have hη : 0 < η := lt_min one_pos (div_pos (Real.rpow_pos_of_pos hκ' _) hB)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηB : (η * B) ^ (d - 2) ≤ κ := by
    have h : η * B ≤ (κ : ℝ) ^ (((d - 2 : ℕ) : ℝ)⁻¹) := (le_div_iff₀ hB).1 (min_le_right _ _)
    exact (pow_le_pow_left₀ (mul_nonneg hη.le hB.le) h _).trans_eq
      (Real.rpow_inv_natCast_pow hκ'.le hm)
  set M' : ℝ := C * M / κ with hM'def
  have hM' : 0 < M' := div_pos (mul_pos hC hM) hκ'
  set k : ℝ := η ^ (d - 2) / (4 ^ d * (1 + M') * C) with hkdef
  have hk : 0 < k := by positivity
  refine ⟨c₀ * k.toNNReal, mul_pos hc₀ (Real.toNNReal_pos.2 hk), ?_⟩
  intro D φ ν b s φ₀ ν₀ hD hfin hs hQD hφ₀ hν₀ hφB hM0 hφ hνl hνu Ω _ P N hN
  -- the mean measure of measurable subsets of the cube
  have hint (E : Set (Space d)) (hE : MeasurableSet E) (hEQ : E ⊆ cube b s) :
      intensity D ν E = ∫⁻ p in E, ENNReal.ofReal (ν p) := by
    unfold intensity
    rw [withDensity_apply _ hE, Measure.restrict_restrict hE,
      inter_eq_left.2 (hEQ.trans hQD)]
  have hup (E : Set (Space d)) (hE : MeasurableSet E) (hEQ : E ⊆ cube b s) :
      intensity D ν E ≤ ENNReal.ofReal (C * ν₀) * volume E := by
    rw [hint E hE hEQ, ← setLIntegral_const]
    exact setLIntegral_mono' hE fun p hp ↦ ENNReal.ofReal_le_ofReal (hνu p (hEQ hp))
  have hlow (E : Set (Space d)) (hE : MeasurableSet E) (hEQ : E ⊆ cube b s) :
      ENNReal.ofReal ν₀ * volume E ≤ intensity D ν E := by
    rw [hint E hE hEQ, ← setLIntegral_const]
    exact setLIntegral_mono' hE fun p hp ↦ ENNReal.ofReal_le_ofReal (hνl p (hEQ hp))
  have hQm : MeasurableSet (cube b s) := (isClosed_cube b s).measurableSet
  have hQ : intensity D ν (cube b s) ≤ ENNReal.ofReal (C * ν₀ * s ^ d) := by
    refine (hup _ hQm subset_rfl).trans_eq ?_
    rw [volume_cube b hs.le, ← ENNReal.ofReal_mul (mul_nonneg hC.le hν₀)]
  -- the radius of the small balls and the number of subcubes
  set ρ := η * φ₀ with hρdef
  have hρ : 0 < ρ := mul_pos hη hφ₀
  have hρφ : ρ ≤ φ₀ := mul_le_of_le_one_left hφ₀.le hη1
  set X : ℝ := κ * (s / ρ) ^ (d - 2) with hXdef
  have hX : 1 ≤ X := by
    have h : ρ ≤ η * B * s :=
      (mul_le_mul_of_nonneg_left hφB hη.le).trans_eq (by ring)
    have h' : ρ ^ (d - 2) ≤ κ * s ^ (d - 2) := by
      refine (pow_le_pow_left₀ hρ.le h _).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hηB (pow_nonneg hs.le _)
    rw [hXdef, div_pow, ← mul_div_assoc, one_le_div (pow_pos hρ _)]
    exact h'
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  set n := ⌊X ^ ((d : ℝ)⁻¹)⌋₊ with hndef
  have hn : 0 < n := Nat.floor_pos.2 (Real.one_le_rpow hX (by positivity))
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnX : (n : ℝ) ^ d ≤ X :=
    (pow_le_pow_left₀ hn0.le (Nat.floor_le (Real.rpow_nonneg hX0 _)) d).trans_eq
      (Real.rpow_inv_natCast_pow hX0 hd0)
  have hXn : X ≤ (2 * n : ℝ) ^ d := by
    have h : X ^ ((d : ℝ)⁻¹) ≤ 2 * n := by
      have h1 := Nat.lt_floor_add_one (X ^ ((d : ℝ)⁻¹))
      rw [← hndef] at h1
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact (Real.rpow_inv_natCast_pow hX0 hd0).symm.trans_le
      (pow_le_pow_left₀ (Real.rpow_nonneg hX0 _) h d)
  have hsmall : (n : ℝ) ^ d * ρ ^ (d - 2) ≤ κ * s ^ (d - 2) := by
    refine (mul_le_mul_of_nonneg_right hnX (pow_nonneg hρ.le _)).trans_eq ?_
    rw [hXdef, mul_assoc, ← mul_pow, div_mul_cancel₀ _ hρ.ne']
  set ℓ : ℝ := s / (4 * n) with hℓdef
  have hℓ : 0 < ℓ := by positivity
  let Q'' : (Fin d → Fin n) → Set (Space d) := fun j ↦ cube (subcubeCorner b s j) ℓ
  have hQ''m (j) : MeasurableSet (Q'' j) := (isClosed_cube _ _).measurableSet
  have hQ''Q (j) : Q'' j ⊆ cube b s := fun p hp ↦
    closedBall_subset_cube hn hs hp hℓ.le (mem_closedBall_self le_rfl)
  -- the mean measure of the subcubes
  have hℓM : C * ν₀ * ℓ ^ d ≤ M' := by
    have h1 : κ * s ^ (d - 2) ≤ (2 * n : ℝ) ^ d * ρ ^ (d - 2) := by
      have := mul_le_mul_of_nonneg_right hXn (pow_nonneg hρ.le (d - 2))
      rwa [hXdef, mul_assoc, ← mul_pow, div_mul_cancel₀ _ hρ.ne'] at this
    have h2 : κ * ℓ ^ d ≤ s ^ 2 * ρ ^ (d - 2) := by
      have hsd : s ^ d = s ^ 2 * s ^ (d - 2) := by
        rw [← pow_add]
        congr 1
        omega
      have h4 : (2 * n : ℝ) ^ d ≤ (4 * n : ℝ) ^ d :=
        pow_le_pow_left₀ (by positivity) (by linarith) d
      rw [hℓdef, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), hsd]
      calc κ * (s ^ 2 * s ^ (d - 2)) = s ^ 2 * (κ * s ^ (d - 2)) := by ring
        _ ≤ s ^ 2 * ((4 * n : ℝ) ^ d * ρ ^ (d - 2)) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_right h4 (pow_nonneg hρ.le _))) (sq_nonneg s)
        _ = _ := by ring
    rw [hM'def, le_div_iff₀ hκ']
    calc C * ν₀ * ℓ ^ d * κ = C * ν₀ * (κ * ℓ ^ d) := by ring
      _ ≤ C * ν₀ * (s ^ 2 * φ₀ ^ (d - 2)) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hρ.le hρφ _) (sq_nonneg s))) (mul_nonneg hC.le hν₀)
      _ = C * (s ^ 2 * φ₀ ^ (d - 2) * ν₀) := by ring
      _ ≤ C * M := mul_le_mul_of_nonneg_left hM0 hC.le
  have hprob (j) : ENNReal.ofReal (ν₀ * ℓ ^ d / (1 + M')) ≤ P {ω | N ω (Q'' j) ≠ 0} := by
    have hΛup : intensity D ν (Q'' j) ≤ ENNReal.ofReal (C * ν₀ * ℓ ^ d) := by
      refine (hup _ (hQ''m j) (hQ''Q j)).trans_eq ?_
      rw [volume_cube _ hℓ.le, ← ENNReal.ofReal_mul (mul_nonneg hC.le hν₀)]
    have hΛlow : ENNReal.ofReal (ν₀ * ℓ ^ d) ≤ intensity D ν (Q'' j) := by
      refine le_of_eq_of_le ?_ (hlow _ (hQ''m j) (hQ''Q j))
      rw [volume_cube _ hℓ.le, ← ENNReal.ofReal_mul hν₀]
    have htop : intensity D ν (Q'' j) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΛup
    rw [hN.measure_apply_ne_zero (hQ''m j) htop]
    refine ENNReal.ofReal_le_ofReal ?_
    set u := (intensity D ν (Q'' j)).toReal
    have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
    have huM : u ≤ M' :=
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hΛup).trans hℓM
    have hul : ν₀ * ℓ ^ d ≤ u := (ENNReal.ofReal_le_iff_le_toReal htop).1 hΛlow
    have hexp : Real.exp (-u) ≤ (1 + u)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp u])
    calc ν₀ * ℓ ^ d / (1 + M') ≤ u / (1 + u) :=
          div_le_div₀ hu0 hul (by positivity) (by linarith)
      _ = 1 - (1 + u)⁻¹ := by
          field_simp
          ring
      _ ≤ 1 - Real.exp (-u) := by linarith
  -- the expectation
  have hNm (j) : MeasurableSet {ω | N ω (Q'' j) ≠ 0} :=
    ((Measure.measurable_coe (hQ''m j)).comp hN.1) (measurableSet_singleton (0 : ℝ≥0∞)).compl
  set w : ℝ≥0∞ := c₀ * ENNReal.ofReal (ρ ^ (d - 2)) with hwdef
  have hexpect : w * ∑ j, P {ω | N ω (Q'' j) ≠ 0} ≤
      ∫⁻ ω, capacity (archipelago D φ (N ω) ∩ cube b s) ∂P := by
    classical
    have := sigmaFinite_intensity D ν
    have hsum : ∑ j, P {ω | N ω (Q'' j) ≠ 0} =
        ∫⁻ ω, ∑ j, {ω | N ω (Q'' j) ≠ 0}.indicator 1 ω ∂P := by
      rw [lintegral_finsetSum _ fun j _ ↦ measurable_one.indicator (hNm j)]
      simp_rw [lintegral_indicator_one (hNm _)]
    rw [hsum, ← lintegral_const_mul _
      (Finset.measurable_fun_sum _ fun j _ ↦ measurable_one.indicator (hNm j))]
    refine lintegral_mono_ae ?_
    filter_upwards [hN.ae_isRegularIn hD hfin] with ω hω
    refine le_trans (le_of_eq ?_) (hdet D φ (N ω) b s ρ n hs hρ hn hQD
      (fun p hp ↦ hρφ.trans (hφ p hp)) hsmall {j | N ω (Q'' j) ≠ 0} fun j hj ↦ ?_)
    · rw [Finset.card_filter, Nat.cast_sum]
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      by_cases hj : N ω (Q'' j) = 0 <;> simp [hj]
    · by_contra! h
      exact (Finset.mem_filter.1 hj).2 (hω.apply_eq_zero _ (hQ''m j) h)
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
