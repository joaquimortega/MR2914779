/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Capacity
public import PercolationDiffusion.Poisson

/-!
# The capacity of a random archipelago

The capacity `cap (A_𝒫 ∩ Q)` for a compact set `Q` is a random variable: it is almost surely equal
to `capFunctional D φ Q`, a measurable function of the realisation, which depends only on the points
of the process in the set `hatSet D φ Q` of the possible centres of the balls that meet `Q` (the set
`Q̂` in the proof of Lemma 2). The paper does not discuss measurability.
The variable is an infimum over a countable family of open sets that computes the capacity of all
compact sets. The paper is Carroll, O'Donovan and Ortega-Cerdà, *On Lundh's percolation
diffusion*. Blueprint: `blueprint/M07_RandomCapacity.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {D Q E : Set (Space d)} {φ : Space d → ℝ} {ξ : Measure (Space d)}

/-- The set `Q̂` of the centres `p` in `D` of balls `B̄(p, φ(p))` that meet `Q`. -/
def hatSet (D : Set (Space d)) (φ : Space d → ℝ) (Q : Set (Space d)) : Set (Space d) :=
  {p ∈ D | (closedBall p (φ p) ∩ Q).Nonempty}

/-- `Q̂` is measurable for compact `Q`. -/
theorem measurableSet_hatSet (hD : MeasurableSet D) (hφ : Measurable φ) (hQ : IsCompact Q) :
    MeasurableSet (hatSet D φ Q) := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp [hatSet]
  have h : hatSet D φ Q = D ∩ {p | infDist p Q ≤ φ p} := by
    ext p
    refine and_congr_right fun _ ↦ ⟨fun ⟨q, hq, hqQ⟩ ↦ ?_, fun hp ↦ ?_⟩
    · exact (infDist_le_dist_of_mem hqQ).trans (mem_closedBall'.1 hq)
    · obtain ⟨q, hqQ, hq⟩ := hQ.exists_infDist_eq_dist hne p
      exact ⟨q, mem_closedBall'.2 (hq ▸ hp), hqQ⟩
  rw [h]
  exact hD.inter (measurableSet_le measurable_infDist hφ)

/-- A point of the archipelago is a point of a ball whose centre is an atom of `ξ` in `D`. -/
theorem mem_archipelago_iff {x : Space d} :
    x ∈ archipelago D φ ξ ↔ ∃ p, (p ∈ D ∧ ξ {p} ≠ 0) ∧ x ∈ closedBall p (φ p) := by
  simp only [archipelago, mem_iUnion, exists_prop, mem_ofPred_eq]

/-- A regular realisation has finitely many atoms in `Q̂`, if `Q̂` lies in a compact subset of
`D`. -/
private lemma finite_atoms_hatSet {K : Set (Space d)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hQK : hatSet D φ Q ⊆ K) (hξ : IsRegularIn D ξ) :
    {p ∈ hatSet D φ Q | ξ {p} ≠ 0}.Finite :=
  (hξ.finite_atoms K hKD hK).subset fun _ hp ↦ ⟨hQK hp.1, hp.2⟩

/-- A countable family of open sets that computes the capacity of all compact sets. -/
def capacityBasis (d : ℕ) : ℕ → Set (Space d) :=
  (exists_countable_isOpen_capacity d).choose

/-- The capacity of `A_𝒫 ∩ Q` as a function of the realisation: the infimum of the capacities of
the sets `U` of a countable family of open sets, such that no ball with centre at a point of the
realisation meets `Q \ U`. -/
def capFunctional (D : Set (Space d)) (φ : Space d → ℝ) (Q : Set (Space d))
    (ξ : Measure (Space d)) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : ξ (hatSet D φ (Q \ capacityBasis d n)) = 0), capacity (capacityBasis d n)

private theorem isOpen_capacityBasis (n : ℕ) : IsOpen (capacityBasis d n) :=
  (exists_countable_isOpen_capacity d).choose_spec.1 n

/-- `capFunctional` is measurable. -/
theorem measurable_capFunctional (hD : MeasurableSet D) (hφ : Measurable φ) (hQ : IsCompact Q) :
    Measurable (capFunctional D φ Q) := by
  refine Measurable.iInf fun n ↦ ?_
  have hE : MeasurableSet (hatSet D φ (Q \ capacityBasis d n)) :=
    measurableSet_hatSet hD hφ (hQ.diff (isOpen_capacityBasis n))
  simp only [iInf_eq_if]
  exact Measurable.ite (Measure.measurable_coe hE (measurableSet_singleton 0))
    measurable_const measurable_const

/-- `capFunctional` depends only on the restriction of the realisation to `Q̂`. -/
theorem capFunctional_restrict_hatSet (D : Set (Space d)) (φ : Space d → ℝ) (Q : Set (Space d))
    (ξ : Measure (Space d)) :
    capFunctional D φ Q (ξ.restrict (hatSet D φ Q)) = capFunctional D φ Q ξ := by
  unfold capFunctional
  have h (n : ℕ) : hatSet D φ (Q \ capacityBasis d n) ⊆ hatSet D φ Q := by
    rintro p ⟨hp, q, hq, hq'⟩
    exact ⟨hp, q, hq, hq'.1⟩
  simp only [Measure.restrict_eq_self _ (h _)]

/-- For regular realisations `capFunctional` is the capacity of `A_𝒫 ∩ Q`. The centres of the balls
that meet `Q` are assumed to lie in a compact subset `K` of `D`. -/
theorem capFunctional_eq_capacity (hD : MeasurableSet D) (hφ : Measurable φ) (hQ : IsCompact Q)
    {K : Set (Space d)} (hK : IsCompact K) (hKD : K ⊆ D) (hQK : hatSet D φ Q ⊆ K)
    (hξ : IsRegularIn D ξ) :
    capFunctional D φ Q ξ = capacity (archipelago D φ ξ ∩ Q) := by
  apply le_antisymm
  · have hf := finite_atoms_hatSet hK hKD hQK hξ
    have hA : archipelago D φ ξ ∩ Q =
        ⋃ p ∈ {p ∈ hatSet D φ Q | ξ {p} ≠ 0}, closedBall p (φ p) ∩ Q := by
      ext x
      simp only [mem_archipelago_iff, mem_inter_iff, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨p, ⟨hpD, hp⟩, hxp⟩, hxQ⟩
        exact ⟨p, ⟨⟨hpD, x, hxp, hxQ⟩, hp⟩, hxp, hxQ⟩
      · rintro ⟨p, ⟨hpQ, hp⟩, hxp, hxQ⟩
        exact ⟨⟨p, ⟨hpQ.1, hp⟩, hxp⟩, hxQ⟩
    have hAc : IsCompact (archipelago D φ ξ ∩ Q) := by
      rw [hA]
      exact hf.isCompact_biUnion fun p _ ↦ hQ.inter_left isClosed_closedBall
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    obtain ⟨n, hn, hnt⟩ :=
      (exists_countable_isOpen_capacity d).choose_spec.2 _ hAc t ht
    have h0 : ξ (hatSet D φ (Q \ capacityBasis d n)) = 0 := by
      refine hξ.apply_eq_zero _
        (measurableSet_hatSet hD hφ (hQ.diff (isOpen_capacityBasis n))) fun p hp ↦ ?_
      by_contra hp0
      obtain ⟨hpD, x, hxp, hxQ, hxn⟩ := hp
      exact hxn (hn ⟨mem_archipelago_iff.2 ⟨p, ⟨hpD, hp0⟩, hxp⟩, hxQ⟩)
    exact (iInf₂_le n h0).trans hnt.le
  · refine le_iInf₂ fun n hn ↦ capacity_mono ?_
    rintro x ⟨hx, hxQ⟩
    obtain ⟨p, ⟨hpD, hp⟩, hxp⟩ := mem_archipelago_iff.1 hx
    by_contra hxn
    have hpE : p ∈ hatSet D φ (Q \ capacityBasis d n) := ⟨hpD, x, hxp, hxQ, hxn⟩
    exact hp (measure_mono_null (singleton_subset_iff.2 hpE) hn)

/-- The number of balls does not matter for the upper bound: `cap (A_𝒫 ∩ Q)` is at most the sum of
`φ(p)^(d-2)` over the points `p` in `Q̂`. -/
theorem capacity_archipelago_inter_le (hd : 3 ≤ d) (hφ0 : ∀ p ∈ D, 0 ≤ φ p)
    {K : Set (Space d)} (hK : IsCompact K) (hKD : K ⊆ D) (hQK : hatSet D φ Q ⊆ K)
    (hξ : IsRegularIn D ξ) :
    capacity (archipelago D φ ξ ∩ Q) ≤
      ∫⁻ p in hatSet D φ Q, ENNReal.ofReal (φ p ^ (d - 2)) ∂ξ := by
  have hf := finite_atoms_hatSet hK hKD hQK hξ
  have hsub : archipelago D φ ξ ∩ Q ⊆ ⋃ p : hf.toFinset, closedBall (p : Space d) (φ p) := by
    rintro x ⟨hx, hxQ⟩
    obtain ⟨p, ⟨hpD, hp⟩, hxp⟩ := mem_archipelago_iff.1 hx
    exact mem_iUnion.2 ⟨⟨p, hf.mem_toFinset.2 ⟨⟨hpD, x, hxp, hxQ⟩, hp⟩⟩, hxp⟩
  calc _ ≤ _ := capacity_mono hsub
    _ ≤ _ := capacity_iUnion_le _
    _ = ∑ p ∈ hf.toFinset, capacity (closedBall p (φ p)) := by
        rw [tsum_fintype]
        exact Finset.sum_coe_sort hf.toFinset fun p ↦ capacity (closedBall p (φ p))
    _ ≤ ∑ p ∈ hf.toFinset, ENNReal.ofReal (φ p ^ (d - 2)) * ξ {p} := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp := hf.mem_toFinset.1 hp
        rw [capacity_closedBall hd (hφ0 p hp.1.1)]
        exact le_mul_of_one_le_right' (hξ.one_le p hp.2)
    _ = ∫⁻ p in (hf.toFinset : Set (Space d)), ENNReal.ofReal (φ p ^ (d - 2)) ∂ξ :=
        (lintegral_finset _ _).symm
    _ ≤ _ := lintegral_mono_set fun p hp ↦ (hf.mem_toFinset.1 hp).1

/-- If the centres of the obstacles that meet a compact set lie in a compact subset of the open set
`D`, the capacity of the archipelago in the compact set is a random variable. -/
theorem IsPoissonProcess.aemeasurable_capacity_archipelago {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Space d)} {Λ : Measure (Space d)} [SigmaFinite Λ]
    (hN : IsPoissonProcess P N Λ) (hD : IsOpen D) (hφ : Measurable φ)
    (hΛ : ∀ K ⊆ D, IsCompact K → Λ K < ∞) (hQ : IsCompact Q) {K : Set (Space d)}
    (hK : IsCompact K) (hKD : K ⊆ D) (hQK : hatSet D φ Q ⊆ K) :
    AEMeasurable (fun ω ↦ capacity (archipelago D φ (N ω) ∩ Q)) P := by
  refine ⟨fun ω ↦ capFunctional D φ Q (N ω),
    (measurable_capFunctional hD.measurableSet hφ hQ).comp hN.1, ?_⟩
  filter_upwards [hN.ae_isRegularIn hD hΛ] with ω hω
  exact (capFunctional_eq_capacity hD.measurableSet hφ hQ hK hKD hQK hω).symm

/-- If the centres of the obstacles that meet a compact subset of the open set `D` lie in a compact
subset of `D`, the complement in `D` of the archipelago of a regular realisation is open. -/
theorem isOpen_diff_archipelago_of_hatSet_subset (hD : IsOpen D)
    (hK : ∀ Q ⊆ D, IsCompact Q → ∃ K ⊆ D, IsCompact K ∧ hatSet D φ Q ⊆ K)
    (hξ : IsRegularIn D ξ) : IsOpen (D \ archipelago D φ ξ) := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  obtain ⟨r, hr0, hV⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hx.1)
  obtain ⟨K, hKD, hKc, hVK⟩ := hK _ hV (isCompact_closedBall _ _)
  set F : Set (Space d) := ⋃ p ∈ {p ∈ K | ξ {p} ≠ 0}, closedBall p (φ p)
  have hF : IsClosed F :=
    (hξ.finite_atoms K hKD hKc).isClosed_biUnion fun _ _ ↦ isClosed_closedBall
  have hxF : x ∉ F := by
    intro hxF
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxF
    exact hx.2 (mem_archipelago_iff.2 ⟨p, ⟨hKD hp.1, hp.2⟩, hxp⟩)
  filter_upwards [ball_mem_nhds x hr0, hF.isOpen_compl.mem_nhds hxF] with y hy hyF
  refine ⟨hV (ball_subset_closedBall hy), fun hyA ↦ ?_⟩
  obtain ⟨p, hp, hyp⟩ := mem_archipelago_iff.1 hyA
  have hpK : p ∈ K := hVK ⟨hp.1, y, hyp, ball_subset_closedBall hy⟩
  exact hyF (mem_iUnion₂.2 ⟨p, ⟨hpK, hp.2⟩, hyp⟩)

end PD
