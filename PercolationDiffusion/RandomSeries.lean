/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Admissible
public import TauCeti.Probability.IndependentSeries.ThreeSeries

/-!
# Lemma 2 and Lemma 4: the series `W(A_𝒫, τ)` as a random variable

The event `W(A_𝒫, τ) < ∞` has probability `0` or `1` (`lemma2`, Lemma 2 of the paper in terms of
the series (13)), and it has probability `1` if and only if `𝔼 [W(A_𝒫, τ)] < ∞` (`lemma4`,
Lemma 4). The cubes are divided into finitely many groups, such that the sets `Q̂` of the cubes of
one group are disjoint. The terms of the series that belong to one group are independent and
uniformly bounded; the zero-one law of Kolmogorov gives Lemma 2, and the three-series theorem gives
Lemma 4. Blueprint: `blueprint/M09_RandomSeries.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (Space d)}
  {φ ν : Space d → ℝ} {a : ℕ → Space d} {ℓ : ℕ → ℝ}

/-- Greedy colouring: if every `k` is related to at most `n` indices, the indices can be divided
into `n + 1` groups such that different related indices are in different groups. -/
theorem exists_colouring {r : ℕ → ℕ → Prop} (hsymm : ∀ j k, r j k → r k j) {n : ℕ}
    (hn : ∀ k, {j | r j k}.encard ≤ n) :
    ∃ g : ℕ → Fin (n + 1), ∀ j k, j ≠ k → r j k → g j ≠ g k := by
  have step (k : ℕ) (f : (j : ℕ) → j < k → Fin (n + 1)) :
      ∃ c : Fin (n + 1), ∀ j (hj : j < k), r j k → f j hj ≠ c := by
    have hfin : {j | r j k}.Finite := finite_of_encard_le_coe (hn k)
    have hcard : hfin.toFinset.card ≤ n := by
      have := hn k
      rw [hfin.encard_eq_coe_toFinset_card] at this
      exact_mod_cast this
    let S := hfin.toFinset.image fun j ↦ if h : j < k then f j h else 0
    have hS : S.card < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans hcard)
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
    refine ⟨c, fun j hj hr hjc ↦ hc (Finset.mem_image.2 ⟨j, hfin.mem_toFinset.2 hr, ?_⟩)⟩
    simp [hj, hjc]
  choose c hc using step
  let g : ℕ → Fin (n + 1) := WellFounded.fix Nat.lt_wfRel.wf c
  have hg (k : ℕ) : g k = c k fun j _ ↦ g j := WellFounded.fix_eq _ c k
  have key (j k : ℕ) (hjk : j < k) (hr : r j k) : g j ≠ g k := by
    rw [hg k]; exact hc k (fun j _ ↦ g j) j hjk hr
  refine ⟨g, fun j k hjk hr ↦ ?_⟩
  rcases hjk.lt_or_gt with h | h
  · exact key j k h hr
  · exact (key k j h (hsymm _ _ hr)).symm

/-- A series of independent random variables with values in `[0, ∞]` is finite with probability `0`
or `1`, if its terms are finite. -/
theorem measure_tsum_ne_top_eq_zero_or_one {ι : Type*} [Countable ι] {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) (hfin : ∀ k ω, X k ω ≠ ∞) :
    P {ω | ∑' k, X k ω ≠ ∞} = 0 ∨ P {ω | ∑' k, X k ω ≠ ∞} = 1 := by
  have := hind.isProbabilityMeasure
  let s : ι → MeasurableSpace Ω := fun i ↦ MeasurableSpace.comap (X i) inferInstance
  refine measure_zero_or_one_of_measurableSet_limsup (s := s) (f := cofinite)
    (p := Set.Finite) (ns := fun F : Finset ι ↦ (F : Set ι)) (fun i ↦ (hX i).comap_le)
    hind (fun t ht ↦ by simpa [mem_cofinite] using ht)
    (directed_of_isDirected_le fun _ _ h ↦ Finset.coe_subset.2 h)
    (fun F ↦ F.finite_toSet) (fun i ↦ ⟨{i}, by simp⟩) ?_
  rw [limsup_eq_iInf_iSup]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro t ht
  rw [mem_cofinite] at ht
  let m : MeasurableSpace Ω := ⨆ i ∈ t, s i
  have hle (i : t) : s i ≤ m := le_iSup₂ (f := fun (i : ι) (_ : i ∈ t) ↦ s i) i.val i.property
  have hm : Measurable[m] fun ω ↦ ∑' i : t, X i ω := by
    refine Measurable.tsum fun i ↦ ?_
    exact (comap_measurable (X i)).mono (hle i) le_rfl
  have heq : {ω | ∑' k, X k ω ≠ ∞} = {ω | ∑' i : t, X i ω ≠ ∞} := by
    ext ω
    have := ht.fintype
    have hc : ∑' i : (tᶜ : Set ι), X i ω ≠ ∞ := by
      rw [tsum_fintype]
      exact ENNReal.sum_ne_top.2 fun i _ ↦ hfin i ω
    have := Summable.tsum_add_tsum_compl (f := fun i ↦ X i ω) (s := t)
      CompleteLattice.summable CompleteLattice.summable
    rw [mem_ofPred_eq, mem_ofPred_eq, ← this, ENNReal.add_ne_top, and_iff_left hc]
  rw [heq]
  exact hm (measurableSet_singleton ∞).compl

/-- A series of independent, uniformly bounded, nonnegative random variables that is finite almost
surely has finite expectation. This is the consequence of the three-series theorem that the proof of
Lemma 4 uses. -/
theorem tsum_lintegral_ne_top_of_ae {ι : Type*} [Countable ι] {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P) {B : ℝ≥0} (hB : ∀ k ω, X k ω ≤ B)
    (h : ∀ᵐ ω ∂P, ∑' k, X k ω ≠ ∞) : ∑' k, ∫⁻ ω, X k ω ∂P ≠ ∞ := by
  have := hind.isProbabilityMeasure
  have hfinB (k : ι) : ∫⁻ ω, X k ω ∂P ≠ ∞ := by
    refine ((lintegral_mono (hB k)).trans_lt ?_).ne
    simp
  cases finite_or_infinite ι
  · have := Fintype.ofFinite ι
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun k _ ↦ hfinB k
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ι) := nonempty_equiv_of_countable
  rw [← e.tsum_eq]
  have h' : ∀ᵐ ω ∂P, ∑' n, X (e n) ω ≠ ∞ := by
    filter_upwards [h] with ω hω
    rwa [e.tsum_eq fun k ↦ X k ω]
  let Y : ℕ → Ω → ℝ := fun n ω ↦ (X (e n) ω).toReal
  have hY : iIndepFun Y P :=
    (hind.precomp e.injective).comp (fun _ ↦ ENNReal.toReal) fun _ ↦ ENNReal.measurable_toReal
  have hYm (n : ℕ) : AEMeasurable (Y n) P := (hX (e n)).ennreal_toReal.aemeasurable
  have hXtop (n : ℕ) (ω : Ω) : X (e n) ω ≠ ∞ := ((hB _ ω).trans_lt ENNReal.coe_lt_top).ne
  have hYB (n : ℕ) (ω : Ω) : |Y n ω| ≤ B + 1 := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    have : Y n ω ≤ B := by
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hB (e n) ω)
    linarith
  have hc : (0 : ℝ) < B + 1 := by positivity
  have h3 := (TauCeti.Probability.ae_exists_tendsto_partialSum_iff_threeSeries Y hY hYm hc).1 (by
    filter_upwards [h'] with ω hω
    have hs := ENNReal.summable_toReal hω
    exact ⟨_, hs.hasSum.tendsto_sum_nat.congr fun n ↦
      (TauCeti.Probability.partialSum_apply Y n ω).symm⟩)
  obtain ⟨m, hm⟩ := (TauCeti.Probability.threeSeries_iff.1 h3).2.1
  have hint (n : ℕ) : ∫ ω, Real.truncate (B + 1) (Y n ω) ∂P = (∫⁻ ω, X (e n) ω ∂P).toReal := by
    rw [← integral_toReal (hX _).aemeasurable (ae_of_all _ fun ω ↦ (hXtop n ω).lt_top)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ Real.truncate_of_abs_le (hYB n ω))
  simp only [hint] at hm
  have hs : Summable fun n ↦ (∫⁻ ω, X (e n) ω ∂P).toReal :=
    ((hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) m).2 hm).summable
  have := hs.tsum_ofReal_ne_top
  simpa only [ENNReal.ofReal_toReal (hfinB _)] using this

/-- The terms of the Wiener-type series are uniformly bounded. -/
theorem exists_term_le (hd : 3 ≤ d) :
    ∃ B : ℝ≥0, ∀ (a : ℕ → Space d) (ℓ : ℕ → ℝ), IsWhitney a ℓ →
      ∀ (A : Set (Space d)) (τ : sphere (0 : Space d) 1) (k : ℕ),
        ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) *
          capacity (A ∩ cube (a k) (ℓ k)) ≤ B := by
  refine ⟨1, fun a ℓ hW A τ k ↦ ?_⟩
  have hℓ := hW.pos k
  have hd1 : (1 : ℝ) ≤ √d := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ d)
  set r := √d * ℓ k
  have hr0 : 0 < r := mul_pos (by linarith) hℓ
  have hsub : A ∩ cube (a k) (ℓ k) ⊆ closedBall (a k) r := fun x hx ↦
    dist_le_of_mem_cube hx.2 (corner_mem_cube _ hℓ.le)
  have hcap : capacity (A ∩ cube (a k) (ℓ k)) ≤ ENNReal.ofReal (r ^ (d - 2)) :=
    (capacity_mono hsub).trans_eq (capacity_closedBall hd hr0.le _)
  refine (mul_le_mul_right hcap _).trans ?_
  rw [← ENNReal.ofReal_mul' (by positivity), ENNReal.coe_one, ENNReal.ofReal_le_one]
  have hρ : r ≤ infDist (τ : Space d) (cube (a k) (ℓ k)) := hW.le_infDist k τ
  have hrd : r ^ d = r ^ (d - 2) * r ^ 2 := by rw [← pow_add]; congr 1; omega
  have hℓr : ℓ k ≤ r := le_mul_of_one_le_left hℓ.le hd1
  calc ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d * r ^ (d - 2)
      ≤ ℓ k ^ 2 / r ^ d * r ^ (d - 2) := by gcongr
    _ = ℓ k ^ 2 / r ^ 2 := by rw [hrd]; field_simp
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_left₀ hℓ.le hℓr 2

/-- The decomposition into finitely many groups of independent random variables, for a general
family of compact sets `Qₖ` in an open set `D` (the proof of Lemma 2). Every `Q̂ₖ` meets at most `n`
of the sets `Q̂ⱼ`. The measurable functions `Yₖ` are almost surely equal to the capacities. -/
theorem exists_independent_groups {D : Set (Space d)} (hD : IsOpen D)
    (hφ : Measurable φ) {Λ : Measure (Space d)} [SigmaFinite Λ] (hN : IsPoissonProcess P N Λ)
    (hΛ : ∀ K ⊆ D, IsCompact K → Λ K < ∞) {Q : ℕ → Set (Space d)} (hQ : ∀ k, IsCompact (Q k))
    (hK : ∀ k, ∃ K ⊆ D, IsCompact K ∧ hatSet D φ (Q k) ⊆ K) {n : ℕ}
    (hn : ∀ k, {j | (hatSet D φ (Q j) ∩ hatSet D φ (Q k)).Nonempty}.encard ≤ n) :
    ∃ (g : ℕ → Fin (n + 1)) (Y : ℕ → Ω → ℝ≥0∞), (∀ k, Measurable (Y k)) ∧
      (∀ᵐ ω ∂P, ∀ k, Y k ω = capacity (archipelago D φ (N ω) ∩ Q k)) ∧
      (∀ k ω, Y k ω ≤ capacity (Q k)) ∧ ∀ i, iIndepFun (fun k : {k // g k = i} ↦ Y k) P := by
  obtain ⟨g, hg⟩ := exists_colouring
    (r := fun j k ↦ (hatSet D φ (Q j) ∩ hatSet D φ (Q k)).Nonempty)
    (fun j k h ↦ by rwa [inter_comm]) hn
  let F : ℕ → Measure (Space d) → ℝ≥0∞ := fun k ξ ↦
    min (capFunctional D φ (Q k) ξ) (capacity (Q k))
  have hF (k : ℕ) : Measurable (F k) :=
    (measurable_capFunctional hD.measurableSet hφ (hQ k)).min measurable_const
  refine ⟨g, fun k ω ↦ F k (N ω), fun k ↦ (hF k).comp hN.1, ?_, fun k ω ↦ min_le_right _ _,
    fun i ↦ ?_⟩
  · filter_upwards [hN.ae_isRegularIn hD hΛ] with ω hω k
    obtain ⟨K, hKD, hKc, hQK⟩ := hK k
    simp only [F, capFunctional_eq_capacity hD.measurableSet hφ (hQ k) hKc hKD hQK hω]
    exact min_eq_left (capacity_mono inter_subset_right)
  · have hdisj : Pairwise (Function.onFun Disjoint
        fun k : {k // g k = i} ↦ hatSet D φ (Q k)) := by
      intro j k hjk
      rw [Function.onFun, Set.disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      exact fun h ↦ hg j k (Subtype.coe_ne_coe.2 hjk) h (j.property.trans k.property.symm)
    have h := (hN.iIndepFun_restrict
      (fun k : {k // g k = i} ↦ measurableSet_hatSet hD.measurableSet hφ (hQ k)) hdisj).comp
      (fun k : {k // g k = i} ↦ F k) fun k ↦ hF k
    simpa only [Function.comp_def, F, capFunctional_restrict_hatSet] using h

/-- A finite sum of measurable functions with values in `[0, ∞]`, each finite with probability `0`
or `1`, is finite with probability `0` or `1`. -/
private lemma measure_sum_ne_top_eq_zero_or_one [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {S : ι → Ω → ℝ≥0∞} (hS : ∀ i, Measurable (S i))
    (h01 : ∀ i, P {ω | S i ω ≠ ∞} = 0 ∨ P {ω | S i ω ≠ ∞} = 1) :
    P {ω | ∑ i, S i ω ≠ ∞} = 0 ∨ P {ω | ∑ i, S i ω ≠ ∞} = 1 := by
  by_cases h0 : ∃ i, P {ω | S i ω ≠ ∞} = 0
  · obtain ⟨i, hi⟩ := h0
    refine Or.inl (measure_mono_null (fun ω hω ↦ ?_) hi)
    exact ENNReal.sum_ne_top.1 hω i (Finset.mem_univ _)
  push Not at h0
  have h1 : ∀ᵐ ω ∂P, ∀ i, S i ω ≠ ∞ := by
    rw [ae_all_iff]
    intro i
    have hm : MeasurableSet {ω | S i ω ≠ ∞} := (hS i (measurableSet_singleton ∞)).compl
    exact (mem_ae_iff_prob_eq_one hm).2 ((h01 i).resolve_left (h0 i))
  refine Or.inr ?_
  have h2 : ∀ᵐ ω ∂P, ω ∈ {ω | ∑ i, S i ω ≠ ∞} := by
    filter_upwards [h1] with ω hω
    exact ENNReal.sum_ne_top.2 fun i _ ↦ hω i
  have hm : MeasurableSet {ω | ∑ i, S i ω ≠ ∞} :=
    ((Finset.measurable_fun_sum _ fun i _ ↦ hS i) (measurableSet_singleton ∞)).compl
  exact (mem_ae_iff_prob_eq_one hm).1 h2

/-- A series of uniformly bounded random variables with values in `[0, ∞]` that are independent in
each of finitely many groups is finite with probability `0` or `1`, and it is finite almost surely
if and only if its expected value is finite. -/
private lemma tsum_zero_one_of_independent_groups [IsProbabilityMeasure P] {ι κ : Type*}
    [Countable ι] [Finite κ] {X : ι → Ω → ℝ≥0∞} (hX : ∀ k, Measurable (X k)) {B : ℝ≥0}
    (hB : ∀ k ω, X k ω ≤ B) (g : ι → κ)
    (hind : ∀ i, iIndepFun (fun k : {k // g k = i} ↦ X k) P) :
    (P {ω | ∑' k, X k ω ≠ ∞} = 0 ∨ P {ω | ∑' k, X k ω ≠ ∞} = 1) ∧
      (∫⁻ ω, ∑' k, X k ω ∂P ≠ ∞ ↔ ∀ᵐ ω ∂P, ∑' k, X k ω ≠ ∞) := by
  have := Fintype.ofFinite κ
  let S : κ → Ω → ℝ≥0∞ := fun i ω ↦ ∑' k : {k // g k = i}, X k ω
  have hSm (i : κ) : Measurable (S i) := Measurable.tsum fun k ↦ hX k
  have hXS (ω : Ω) : ∑' k, X k ω = ∑ i, S i ω := by
    rw [← (Equiv.sigmaFiberEquiv g).tsum_eq,
      Summable.tsum_sigma' (fun _ ↦ CompleteLattice.summable) CompleteLattice.summable,
      tsum_fintype]
    rfl
  simp only [hXS]
  constructor
  · exact measure_sum_ne_top_eq_zero_or_one hSm fun i ↦
      measure_tsum_ne_top_eq_zero_or_one (X := fun k : {k // g k = i} ↦ X k)
        (fun k ↦ hX k) (hind i) fun k ω ↦ ((hB _ ω).trans_lt ENNReal.coe_lt_top).ne
  have hSsum : Measurable fun ω ↦ ∑ i, S i ω := Finset.measurable_fun_sum _ fun i _ ↦ hSm i
  refine ⟨fun h ↦ (ae_lt_top' hSsum.aemeasurable h).mono fun ω hω ↦ hω.ne, fun h ↦ ?_⟩
  rw [lintegral_finsetSum _ fun i _ ↦ hSm i]
  refine ENNReal.sum_ne_top.2 fun i _ ↦ ?_
  simp only [S]
  rw [lintegral_tsum fun k : {k // g k = i} ↦ (hX k).aemeasurable]
  refine tsum_lintegral_ne_top_of_ae (X := fun k : {k // g k = i} ↦ X k)
    (fun k ↦ hX k) (hind i) (B := B) (fun k ω ↦ hB _ ω) ?_
  filter_upwards [h] with ω hω
  exact ENNReal.sum_ne_top.1 hω i (Finset.mem_univ _)

/-- Lemmas 2 and 4 for a general family of compact sets and a general sequence of weights `wₖ` with
`wₖ cap Qₖ` bounded: the series `∑ wₖ cap (A_𝒫 ∩ Qₖ)` is finite with probability `0` or `1`, and it
is finite almost surely if and only if its expected value is finite. -/
theorem tsum_mul_capacity_zero_one {D : Set (Space d)} (hD : IsOpen D)
    (hφ : Measurable φ) {Λ : Measure (Space d)} [SigmaFinite Λ] (hN : IsPoissonProcess P N Λ)
    (hΛ : ∀ K ⊆ D, IsCompact K → Λ K < ∞) {Q : ℕ → Set (Space d)} (hQ : ∀ k, IsCompact (Q k))
    (hK : ∀ k, ∃ K ⊆ D, IsCompact K ∧ hatSet D φ (Q k) ⊆ K) {n : ℕ}
    (hn : ∀ k, {j | (hatSet D φ (Q j) ∩ hatSet D φ (Q k)).Nonempty}.encard ≤ n) {w : ℕ → ℝ≥0∞}
    {B : ℝ≥0} (hw : ∀ k, w k * capacity (Q k) ≤ B) :
    (P {ω | ∑' k, w k * capacity (archipelago D φ (N ω) ∩ Q k) ≠ ∞} = 0 ∨
        P {ω | ∑' k, w k * capacity (archipelago D φ (N ω) ∩ Q k) ≠ ∞} = 1) ∧
      (∫⁻ ω, ∑' k, w k * capacity (archipelago D φ (N ω) ∩ Q k) ∂P ≠ ∞ ↔
        ∀ᵐ ω ∂P, ∑' k, w k * capacity (archipelago D φ (N ω) ∩ Q k) ≠ ∞) := by
  have := hN.isProbabilityMeasure
  obtain ⟨g, Y, hYm, hYae, hYle, hind⟩ :=
    exists_independent_groups hD hφ hN hΛ hQ hK hn
  let X : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ w k * Y k ω
  have hae : ∀ᵐ ω ∂P, ∑' k, w k * capacity (archipelago D φ (N ω) ∩ Q k) = ∑' k, X k ω := by
    filter_upwards [hYae] with ω hω
    exact tsum_congr fun k ↦ by simp only [X, hω k]
  have hset : {ω | ∑' k, w k * capacity (archipelago D φ (N ω) ∩ Q k) ≠ ∞} =ᵐ[P]
      {ω | ∑' k, X k ω ≠ ∞} := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hae] with ω hω
    simp only [hω]
  rw [measure_congr hset, lintegral_congr_ae hae,
    eventually_congr (hae.mono fun ω hω ↦ by rw [hω])]
  exact tsum_zero_one_of_independent_groups (fun k ↦ (hYm k).const_mul _)
    (fun k ω ↦ (mul_le_mul_right (hYle k ω) _).trans (hw k)) g fun i ↦
      (hind i).comp (fun k x ↦ w k * x) fun _ ↦ measurable_const_mul _

/-- The zero-one law and the criterion with the expected value, for the series (13). -/
private theorem series_zero_one (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) (hW : IsWhitney a ℓ)
    (τ : sphere (0 : Space d) 1) :
    (P {ω | wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ≠ ∞} = 0 ∨
        P {ω | wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ≠ ∞} = 1) ∧
      (∫⁻ ω, wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ∂P ≠ ∞ ↔
        ∀ᵐ ω ∂P, wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ≠ ∞) := by
  have := sigmaFinite_intensity (ball (0 : Space d) 1) ν
  obtain ⟨n, hn⟩ := h.exists_encard_hatSet_le (by omega) hW
  obtain ⟨B, hB⟩ := exists_term_le hd
  refine tsum_mul_capacity_zero_one isOpen_ball h.measurable_radius hN
    (fun K hK hc ↦ h.intensity_lt_top hK hc) (fun k ↦ isCompact_cube (a k) (ℓ k))
    (fun k ↦ h.exists_hatSet_subset (hW.subset_ball k) (isCompact_cube _ _)) hn (B := B)
    fun k ↦ ?_
  simpa only [univ_inter] using hB a ℓ hW univ τ k

/-- **Lemma 2**, in terms of the series (13): the event `W(A_𝒫, τ) < ∞` has probability `0` or
`1`. -/
theorem lemma2 (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) (hW : IsWhitney a ℓ)
    (τ : sphere (0 : Space d) 1) :
    P {ω | wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ≠ ∞} = 0 ∨
      P {ω | wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ≠ ∞} = 1 := by
  exact (series_zero_one hd h hN hW τ).1

/-- **Lemma 4.** The expected value of `W(A_𝒫, τ)` is finite if and only if the series is
convergent for almost all realisations. -/
theorem lemma4 (hd : 3 ≤ d) (h : Admissible φ ν)
    (hN : IsPoissonProcess P N (intensity (ball 0 1) ν)) (hW : IsWhitney a ℓ)
    (τ : sphere (0 : Space d) 1) :
    ∫⁻ ω, wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ∂P ≠ ∞ ↔
      ∀ᵐ ω ∂P, wienerSeries a ℓ (archipelago (ball 0 1) φ (N ω)) τ ≠ ∞ := by
  exact (series_zero_one hd h hN hW τ).2

end PD
