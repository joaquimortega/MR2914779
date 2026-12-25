/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Green
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution

/-!
# A superharmonic function and its limit measure

Let Green potentials `G fₙ` of nonnegative densities converge to `v`, locally uniformly in the
ball (`GreenApprox.lean` provides such `fₙ` for superharmonic `v` with values in `[0, 1]`). The
measures `(1 - |y|) fₙ(y) dy` have bounded mass, so they have a weak limit `Λ` on the closed ball.
It plays the role of the Riesz measure of `v` and of its boundary measure at the same time. This
file constructs `Λ` and gives the properties that Lemma 1 of Carroll, O'Donovan and
Ortega-Cerdà, *On Lundh's percolation diffusion* (p. 1992) needs: an upper bound for the kernel
integrals, a bound for capacities, and the absence of atoms in the ball.
Blueprint: `blueprint/M05_LemmaOne.md`, Part 2.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace PD

variable {d : ℕ} {v : Space d → ℝ} {Λ : Measure (Space d)}

/-- `Λ` is a limit measure of `v`: (a) the integrals of the quotient kernel with pole `x` against
`Λ`, away from `x`, are at most `v x`; (b) if the part of `v` that comes from the complement of a
cut-off `χ` is at most `1 - δ` on a compact set `Q`, then the set where `v ≥ 1` in `Q` has
capacity at most `C δ⁻¹ ∫ χ(y) / (1 - |y|) dΛ(y)`, with `C = 2 newtonConst d`. -/
structure IsLimitMeasure (v : Space d → ℝ) (Λ : Measure (Space d)) : Prop where
  /-- `Λ` is finite. -/
  isFiniteMeasure : IsFiniteMeasure Λ
  /-- `Λ` is carried by the closed ball. -/
  compl_closedBall : Λ (closedBall 0 1)ᶜ = 0
  /-- The kernel integrals are at most `v`. -/
  integral_le : ∀ x ∈ ball (0 : Space d) 1, ∀ ψ : Space d → ℝ, Continuous ψ → (∀ y, 0 ≤ ψ y) →
    (∀ y, ψ y ≤ 1) → (∀ᶠ y in 𝓝 x, ψ y = 0) →
      ∫ y, ψ y * quotientKernel d x y ∂Λ ≤ v x
  /-- The bound for the capacity. -/
  capacity_le : ∀ (Q E : Set (Space d)) (χ : Space d → ℝ) (δ : ℝ), IsCompact Q → E ⊆ Q →
    Q ⊆ ball 0 1 → Continuous χ → (∀ y, 0 ≤ χ y) → (∀ y, χ y ≤ 1) → tsupport χ ⊆ ball 0 1 →
    (∀ᶠ y in 𝓝ˢ Q, χ y = 1) → 0 < δ → (∀ x ∈ E, 1 ≤ v x) →
    (∀ x ∈ Q, ∫ y, (1 - χ y) * quotientKernel d x y ∂Λ ≤ 1 - δ) →
      capacity E ≤ ENNReal.ofReal (2 * newtonConst d / δ * ∫ y, χ y / (1 - ‖y‖) ∂Λ)

private theorem eq_zero_of_one_le_norm {f : Space d → ℝ} (hsupp : tsupport f ⊆ ball 0 1)
    {y : Space d} (hy : 1 ≤ ‖y‖) : f y = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ (mem_ball_zero_iff.1 (hsupp hm)).not_ge hy

private theorem hasCompactSupport_of_tsupport_subset_ball {f : Space d → ℝ}
    (hsupp : tsupport f ⊆ ball 0 1) : HasCompactSupport f :=
  (isCompact_closedBall (0 : Space d) 1).of_isClosed_subset (isClosed_tsupport f)
    (hsupp.trans ball_subset_closedBall)

private theorem one_sub_norm_mul_nonneg {f : Space d → ℝ} (hf0 : ∀ y, 0 ≤ f y)
    (hsupp : tsupport f ⊆ ball 0 1) (y : Space d) : 0 ≤ (1 - ‖y‖) * f y := by
  by_cases hy : ‖y‖ < 1
  · exact mul_nonneg (by linarith) (hf0 y)
  · simp [eq_zero_of_one_le_norm hsupp (not_lt.1 hy)]

/-- The product of the Green kernel with a continuous density supported in the ball is
integrable. -/
private theorem integrable_green_mul (hd : 3 ≤ d) {f : Space d → ℝ} (hf : Continuous f)
    (hf0 : ∀ y, 0 ≤ f y) (hsupp : tsupport f ⊆ ball 0 1) {x : Space d} (hx : ‖x‖ < 1) :
    Integrable fun y ↦ ballGreenKernel d x y * f y := by
  have : NeZero d := ⟨by omega⟩
  have hcs := hasCompactSupport_of_tsupport_subset_ball hsupp
  have hN : Integrable fun y ↦ newtonianKernel d (y - x) * f y := by
    have h := (locallyIntegrable_newtonianKernel d).integrable_smul_right_of_hasCompactSupport
      (g := fun z ↦ f (z + x)) (by fun_prop)
      (hcs.comp_homeomorph (Homeomorph.addRight x))
    simpa [mul_comm] using h.comp_sub_right x
  refine hN.mono' (((measurable_ballGreenKernel d).comp measurable_prodMk_left).mul
    hf.measurable).aestronglyMeasurable ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) x)] with y hy
  by_cases hfy : f y = 0
  · simp [hfy]
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (hsupp (subset_tsupport f hfy))
  rw [Real.norm_of_nonneg (mul_nonneg (ballGreenKernel_pos (by omega) hx hy1 hy).le (hf0 y))]
  exact mul_le_mul_of_nonneg_right
    (ballGreenKernel_le_newtonianKernel_sub (by omega) x y) (hf0 y)

/-- A cut-off which is `0` near `c` and `1` at distance at least `η` from `c`. -/
def bump (c : Space d) (η : ℝ) (y : Space d) : ℝ := max 0 (min 1 (2 * dist y c / η - 1))

/-- The cut-off is continuous. -/
theorem continuous_bump (c : Space d) (η : ℝ) : Continuous (bump c η) := by
  unfold bump; fun_prop

/-- The cut-off is nonnegative. -/
theorem bump_nonneg (c : Space d) (η : ℝ) (y : Space d) : 0 ≤ bump c η y :=
  le_max_left _ _

/-- The cut-off is at most `1`. -/
theorem bump_le_one (c : Space d) (η : ℝ) (y : Space d) : bump c η y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- The cut-off vanishes near the pole. -/
theorem bump_eventually_eq_zero (c : Space d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 c, bump c η y = 0 := by
  filter_upwards [ball_mem_nhds c (half_pos hη)] with y hy
  rw [mem_ball] at hy
  refine max_eq_left (min_le_of_right_le ?_)
  rw [sub_nonpos, div_le_one hη]
  linarith

/-- The cut-off is `1` far from the pole. -/
theorem bump_eq_one {c y : Space d} {η : ℝ} (hη : 0 < η) (h : η ≤ dist y c) :
    bump c η y = 1 := by
  have : 1 ≤ 2 * dist y c / η - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith
  rw [bump, min_eq_left this, max_eq_right zero_le_one]

/-- A multiple of the quotient kernel by a cut-off which vanishes near the pole is continuous on
the closed ball. -/
theorem continuousOn_cut_mul_kernel (hd : 3 ≤ d) {ψ : Space d → ℝ} (hψ : Continuous ψ)
    {x : Space d} (hx : ‖x‖ < 1) (h : ∀ᶠ y in 𝓝 x, ψ y = 0) :
    ContinuousOn (fun y ↦ ψ y * quotientKernel d x y) (closedBall 0 1) := by
  intro y hy
  by_cases hxy : y = x
  · subst hxy
    have h0 : (fun z ↦ ψ z * quotientKernel d y z) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [h] with z hz
      simp [hz]
    exact (continuousAt_const.congr h0.symm).continuousWithinAt
  refine hψ.continuousWithinAt.mul ?_
  have hK : ContinuousWithinAt (fun z ↦ quotientKernel d x z) (closedBall 0 1 ∩ {x}ᶜ) y := by
    refine ((continuousOn_quotientKernel hd) (x, y)
      ⟨hx, mem_closedBall_zero_iff.1 hy, Ne.symm hxy⟩).comp
      (continuousWithinAt_const.prodMk continuousWithinAt_id) fun z hz ↦ ?_
    exact ⟨hx, mem_closedBall_zero_iff.1 hz.1, Ne.symm hz.2⟩
  exact (continuousWithinAt_inter (isOpen_compl_singleton.mem_nhds hxy)).1 hK

/-- A multiple of the quotient kernel by a nonnegative cut-off which vanishes near the pole is
nonnegative. -/
theorem mul_quotientKernel_nonneg (hd : 3 ≤ d) {ψ : Space d → ℝ} (hψ0 : ∀ y, 0 ≤ ψ y)
    {x : Space d} (hx : ‖x‖ < 1) (h : ∀ᶠ y in 𝓝 x, ψ y = 0) (y : Space d) :
    0 ≤ ψ y * quotientKernel d x y := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [h.self_of_nhds, zero_mul]
  · exact mul_nonneg (hψ0 y) (quotientKernel_nonneg hd hx hxy)

/-- A function which is continuous on the closed ball is integrable against a finite measure
carried by the closed ball. -/
theorem integrable_of_continuousOn_ball {Λ : Measure (Space d)} [IsFiniteMeasure Λ]
    (hΛ : Λ (closedBall 0 1)ᶜ = 0) {g : Space d → ℝ} (hg : ContinuousOn g (closedBall 0 1)) :
    Integrable g Λ := by
  have h : IntegrableOn g (closedBall 0 1) Λ := hg.integrableOn_compact (isCompact_closedBall 0 1)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hΛ)] at h

/-- Densities of bounded mass on the ball have a weak limit, along an ultrafilter, which is a
finite measure on the closed ball. -/
private theorem exists_weak_limit {h : ℕ → Space d → ℝ} (hc : ∀ n, Continuous (h n))
    (h0 : ∀ n y, 0 ≤ h n y) (hsupp : ∀ n y, 1 ≤ ‖y‖ → h n y = 0) {M : ℝ}
    (hM : ∀ n, ∫ y, h n y ≤ M) :
    ∃ (Λ : Measure (Space d)) (U : Ultrafilter ℕ), IsFiniteMeasure Λ ∧ Λ (closedBall 0 1)ᶜ = 0 ∧
      (U : Filter ℕ) ≤ atTop ∧ ∀ g : Space d → ℝ, ContinuousOn g (closedBall 0 1) →
        Tendsto (fun n ↦ ∫ y, g y * h n y) U (𝓝 (∫ y, g y ∂Λ)) := by
  set K : Set (Space d) := closedBall 0 1
  have hKm : MeasurableSet K := isClosed_closedBall.measurableSet
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hout : ∀ n, ∀ y ∉ K, h n y = 0 := fun n y hy ↦
    hsupp n y (le_of_lt (by simpa [K] using hy))
  have hint : ∀ n, Integrable (h n) := fun n ↦
    (hc n).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 1) (hout n))
  set w : ℕ → Space d → ℝ≥0 := fun n y ↦ (h n y).toNNReal
  have hw : ∀ n, Measurable (w n) := fun n ↦ (hc n).measurable.real_toNNReal
  set l : ℕ → Measure (Space d) := fun n ↦ volume.withDensity fun y ↦ (w n y : ℝ≥0∞)
  have hlfin : ∀ n, IsFiniteMeasure (l n) := fun n ↦
    isFiniteMeasure_withDensity_ofReal (hint n).2
  set m : ℕ → Measure K := fun n ↦ (l n).comap Subtype.val
  have hmfin : ∀ n, IsFiniteMeasure (m n) := fun n ↦
    ⟨by
      rw [show m n univ = l n K from comap_subtypeVal_apply hKm (l n) univ |>.trans (by simp)]
      exact measure_lt_top _ _⟩
  set ν : ℕ → FiniteMeasure K := fun n ↦ ⟨m n, hmfin n⟩
  have hm : ∀ n (g : Space d → ℝ), ∫ z : K, g z ∂(m n) = ∫ y, g y * h n y := by
    intro n g
    rw [integral_subtype_comap hKm, setIntegral_withDensity_eq_setIntegral_smul (hw n) g hKm,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp [w, NNReal.smul_def, Real.coe_toNNReal _ (h0 n y), mul_comm]
    · intro y hy
      simp [w, hout n y hy]
  have hmass : ∀ n, (ν n).mass ≤ M.toNNReal := by
    intro n
    rw [← NNReal.coe_le_coe]
    refine le_trans ?_ (Real.le_coe_toNNReal M)
    have h1 := hm n fun _ ↦ 1
    simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h1
    exact h1.trans_le (hM n)
  set U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨L, -, hL⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace K
    M.toNNReal).ultrafilter_le_nhds (U.map ν)
    (le_principal_iff.2 (mem_map.2 (univ_mem' hmass)))
  have hT : Tendsto ν U (𝓝 L) := hL
  refine ⟨(L : Measure K).map Subtype.val, U, inferInstance, ?_, Ultrafilter.of_le _,
    fun g hg ↦ ?_⟩
  · rw [Measure.map_apply measurable_subtypeVal hKm.compl]
    simp
  · have hgc : Continuous fun z : K ↦ g z := hg.domRestrict
    have h2 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hT)
      (BoundedContinuousFunction.mkOfCompact ⟨_, hgc⟩)
    rw [(MeasurableEmbedding.subtypeVal hKm).integral_map]
    refine h2.congr fun n ↦ ?_
    exact hm n g

/-- The quotient kernel times `(1 - ‖y‖) f(y)` is the Green kernel times `f(y)`. -/
private theorem quotientKernel_mul_density {f : Space d → ℝ} {x y : Space d}
    (hf : 1 ≤ ‖y‖ → f y = 0) :
    quotientKernel d x y * ((1 - ‖y‖) * f y) = ballGreenKernel d x y * f y := by
  by_cases hy1 : ‖y‖ < 1
  · have : 1 - ‖y‖ ≠ 0 := by linarith
    rw [quotientKernel, ite_eq_left hy1]
    field_simp
  · simp [hf (not_lt.1 hy1)]

/-- A cut-off times the quotient kernel is jointly continuous for the pole in `Q` and `y` in the
closed ball, if the cut-off vanishes on a neighbourhood of `Q`. -/
private theorem continuousOn_cut_mul_kernel_prod (hd : 3 ≤ d) {ψ : Space d → ℝ}
    (hψ : Continuous ψ) {Q V : Set (Space d)} (hQb : Q ⊆ ball 0 1) (hVo : IsOpen V)
    (hQV : Q ⊆ V) (hV : ∀ y ∈ V, ψ y = 0) :
    ContinuousOn (fun p : Space d × Space d ↦ ψ p.2 * quotientKernel d p.1 p.2)
      (Q ×ˢ closedBall 0 1) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  by_cases hyV : y ∈ V
  · have h0 : (fun p : Space d × Space d ↦ ψ p.2 * quotientKernel d p.1 p.2)
        =ᶠ[𝓝 (x, y)] fun _ ↦ 0 := by
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hVo.mem_nhds hyV)] with p hp
      simp [hV p.2 hp]
    exact (continuousAt_const.congr h0.symm).continuousWithinAt
  have hxy : x ≠ y := fun e ↦ hyV (e ▸ hQV hx)
  refine (hψ.comp continuous_snd).continuousWithinAt.mul ?_
  refine ((continuousOn_quotientKernel hd) (x, y)
    ⟨mem_ball_zero_iff.1 (hQb hx), mem_closedBall_zero_iff.1 hy, hxy⟩).mono_of_mem_nhdsWithin ?_
  have hne : {p : Space d × Space d | p.1 ≠ p.2} ∈ 𝓝 (x, y) :=
    (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hxy
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hne] with p hp hp'
  exact ⟨mem_ball_zero_iff.1 (hQb hp.1), mem_closedBall_zero_iff.1 hp.2, hp'⟩

/-- Weak convergence of densities of bounded mass gives an upper bound for the integrals of a
kernel which is uniform over a compact set of parameters, by a finite net. -/
private theorem eventually_forall_integral_mul_le {h : ℕ → Space d → ℝ}
    (hc : ∀ n, Continuous (h n)) (h0 : ∀ n y, 0 ≤ h n y) (hsupp : ∀ n y, 1 ≤ ‖y‖ → h n y = 0)
    {M : ℝ} (hM : ∀ n, ∫ y, h n y ≤ M) [IsFiniteMeasure Λ] {U : Filter ℕ}
    (hw : ∀ g : Space d → ℝ, ContinuousOn g (closedBall 0 1) →
      Tendsto (fun n ↦ ∫ y, g y * h n y) U (𝓝 (∫ y, g y ∂Λ)))
    {Q : Set (Space d)} (hQ : IsCompact Q) {H : Space d × Space d → ℝ}
    (hH : ContinuousOn H (Q ×ˢ closedBall 0 1)) {a : ℝ}
    (ha : ∀ x ∈ Q, ∫ y, H (x, y) ∂Λ ≤ a) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in U, ∀ x ∈ Q, ∫ y, H (x, y) * h n y ≤ a + η := by
  have hHi : ∀ x ∈ Q, ContinuousOn (fun y ↦ H (x, y)) (closedBall 0 1) := fun x hx ↦
    hH.comp (Continuous.prodMk_right x).continuousOn fun y hy ↦ ⟨hx, hy⟩
  have hhout : ∀ n, ∀ y ∉ closedBall (0 : Space d) 1, h n y = 0 := fun n y hy ↦
    hsupp n y (le_of_lt (by simpa using hy))
  have hhi : ∀ n, Integrable (h n) := fun n ↦
    (hc n).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 1) (hhout n))
  have hHh : ∀ x ∈ Q, ∀ n, Integrable fun y ↦ H (x, y) * h n y := by
    intro x hx n
    have hon : IntegrableOn (fun y ↦ H (x, y) * h n y) (closedBall 0 1) :=
      ((hHi x hx).mul (hc n).continuousOn).integrableOn_compact (isCompact_closedBall 0 1)
    exact hon.integrable_of_forall_notMem_eq_zero fun y hy ↦ by simp [hhout n y hy]
  set M' : ℝ := max M 0 + 1
  have hM'0 : 0 < M' := by positivity
  set ε := η / (2 * M') with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨ρ, hρ, hρH⟩ := Metric.uniformContinuousOn_iff_le.1
    ((hQ.prod (isCompact_closedBall (0 : Space d) 1)).uniformContinuousOn_of_continuous hH) ε hε0
  obtain ⟨t, htQ, htf, htc⟩ := finite_cover_balls_of_compact hQ hρ
  have hev : ∀ᶠ n in U, ∀ c ∈ t, ∫ y, H (c, y) * h n y < ∫ y, H (c, y) ∂Λ + η / 2 := by
    refine (eventually_all_finite htf).2 fun c hcm ↦ ?_
    exact (hw _ (hHi c (htQ hcm))).eventually_lt_const (lt_add_of_pos_right _ (half_pos hη))
  filter_upwards [hev] with n hn x hx
  obtain ⟨c, hcm, hxc⟩ := mem_iUnion₂.1 (htc hx)
  have hcQ := htQ hcm
  have hclose : ∀ y ∈ closedBall (0 : Space d) 1, H (x, y) ≤ H (c, y) + ε := by
    intro y hy
    have := hρH (x, y) ⟨hx, hy⟩ (c, y) ⟨hcQ, hy⟩ (by
      rw [Prod.dist_eq, dist_self]
      exact max_le (mem_ball.1 hxc).le hρ.le)
    rw [Real.dist_eq] at this
    linarith [(abs_le.1 this).2]
  have h1 : ∫ y, H (x, y) * h n y ≤ (∫ y, H (c, y) * h n y) + ε * ∫ y, h n y := by
    rw [← integral_const_mul, ← integral_add (hHh c hcQ n) ((hhi n).const_mul ε)]
    refine integral_mono (hHh x hx n) ((hHh c hcQ n).add ((hhi n).const_mul ε)) fun y ↦ ?_
    by_cases hy : y ∈ closedBall (0 : Space d) 1
    · calc H (x, y) * h n y ≤ (H (c, y) + ε) * h n y :=
            mul_le_mul_of_nonneg_right (hclose y hy) (h0 n y)
        _ = _ := add_mul _ _ _
    · simp [hhout n y hy]
  have h3 : ε * ∫ y, h n y ≤ η / 2 := by
    calc ε * ∫ y, h n y ≤ ε * M' := by
          refine mul_le_mul_of_nonneg_left ((hM n).trans ?_) hε0.le
          linarith [le_max_left M 0]
      _ = η / 2 := by rw [hε]; field_simp
  linarith [hn c hcm, ha c hcQ]

/-- If the Green potential of a density is at least `a` on `E`, the capacity of `E` is at most a
multiple of the mass of the density divided by `a`. -/
private theorem capacity_le_of_le_greenPotential (hd : 3 ≤ d) {g : Space d → ℝ}
    (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (hgs : tsupport g ⊆ ball 0 1) {E : Set (Space d)}
    {a : ℝ} (ha : 0 < a) (hE : ∀ x ∈ E, a ≤ ∫ y, ballGreenKernel d x y * g y) :
    capacity E ≤ ENNReal.ofReal (newtonConst d / a * ∫ y, g y) := by
  have hc0 := newtonConst_pos hd
  have hpot : ∀ x ∈ E, ENNReal.ofReal (a / newtonConst d) ≤
      potential (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) x := by
    intro x hx
    have h4 := (ENNReal.ofReal_le_ofReal (hE x hx)).trans
      (ofReal_greenPotential_le hd hg.measurable hg0 x)
    rw [ENNReal.ofReal_div_of_pos hc0]
    exact ENNReal.div_le_of_le_mul' h4
  have hgi : Integrable g :=
    hg.integrable_of_hasCompactSupport (hasCompactSupport_of_tsupport_subset_ball hgs)
  have hmass : (volume.withDensity fun y ↦ ENNReal.ofReal (g y)) univ =
      ENNReal.ofReal (∫ y, g y) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)]
  have h5 := mul_capacity_le hpot
  rw [hmass] at h5
  have ht0 : ENNReal.ofReal (a / newtonConst d) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h6 := (ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl ENNReal.ofReal_ne_top)).2
    ((mul_comm _ _).trans_le h5)
  rw [← ENNReal.ofReal_div_of_pos (by positivity)] at h6
  refine h6.trans_eq (congrArg _ ?_)
  field_simp

/-- A cut-off supported in the ball, divided by `1 - |y|`, is continuous on the closed ball. -/
private theorem continuousOn_div_one_sub_norm {χ : Space d → ℝ} (hχ : Continuous χ)
    (hχs : tsupport χ ⊆ ball 0 1) :
    ContinuousOn (fun y ↦ χ y / (1 - ‖y‖)) (closedBall 0 1) := by
  intro y _
  by_cases hy1 : ‖y‖ < 1
  · have : 1 - ‖y‖ ≠ 0 := by linarith
    exact (hχ.continuousAt.div (continuousAt_const.sub continuous_norm.continuousAt)
      this).continuousWithinAt
  have hys : y ∉ tsupport χ := fun hm ↦ hy1 (mem_ball_zero_iff.1 (hχs hm))
  have h0 : (fun z ↦ χ z / (1 - ‖z‖)) =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hys] with z hz
    simp [hz]
  exact (continuousAt_const.congr h0.symm).continuousWithinAt

/-- The capacity bound for a weak limit `Λ` of the densities `(1 - ‖y‖) fₙ(y)`. -/
private theorem capacity_le_of_weak_limit (hd : 3 ≤ d) {f : ℕ → Space d → ℝ}
    (hf : ∀ n, Continuous (f n)) (hf0 : ∀ n y, 0 ≤ f n y) (hsupp : ∀ n, tsupport (f n) ⊆ ball 0 1)
    (hlim : ∀ r < 1, TendstoUniformlyOn (fun n x ↦ ∫ y, ballGreenKernel d x y * f n y) v atTop
      (closedBall 0 r))
    {M : ℝ} (hM : ∀ n, ∫ y, (1 - ‖y‖) * f n y ≤ M) [IsFiniteMeasure Λ] {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop)
    (hw : ∀ g : Space d → ℝ, ContinuousOn g (closedBall 0 1) →
      Tendsto (fun n ↦ ∫ y, g y * ((1 - ‖y‖) * f n y)) U (𝓝 (∫ y, g y ∂Λ)))
    {Q E : Set (Space d)} {χ : Space d → ℝ} {δ : ℝ} (hQ : IsCompact Q) (hEQ : E ⊆ Q)
    (hQb : Q ⊆ ball 0 1) (hχ : Continuous χ) (hχ0 : ∀ y, 0 ≤ χ y) (hχs : tsupport χ ⊆ ball 0 1)
    (hχQ : ∀ᶠ y in 𝓝ˢ Q, χ y = 1) (hδ : 0 < δ) (hE : ∀ x ∈ E, 1 ≤ v x)
    (hfar : ∀ x ∈ Q, ∫ y, (1 - χ y) * quotientKernel d x y ∂Λ ≤ 1 - δ) :
    capacity E ≤ ENNReal.ofReal (2 * newtonConst d / δ * ∫ y, χ y / (1 - ‖y‖) ∂Λ) := by
  have hout : ∀ n y, 1 ≤ ‖y‖ → f n y = 0 := fun n _ ↦ eq_zero_of_one_le_norm (hsupp n)
  set h : ℕ → Space d → ℝ := fun n y ↦ (1 - ‖y‖) * f n y with hh
  have hhc : ∀ n, Continuous (h n) := fun n ↦ (continuous_const.sub continuous_norm).mul (hf n)
  have hh0 : ∀ n y, 0 ≤ h n y := fun n ↦ one_sub_norm_mul_nonneg (hf0 n) (hsupp n)
  have hhs : ∀ n y, 1 ≤ ‖y‖ → h n y = 0 := fun n y hy ↦ by simp [hh, hout n y hy]
  have hQ1 : ∀ x ∈ Q, ‖x‖ < 1 := fun x hx ↦ mem_ball_zero_iff.1 (hQb hx)
  have hχc : Continuous fun y ↦ 1 - χ y := continuous_const.sub hχ
  obtain ⟨V, hVo, hQV, hV⟩ := eventually_nhdsSet_iff_exists.1 hχQ
  have hV0 : ∀ y ∈ V, 1 - χ y = 0 := fun y hy ↦ by simp [hV y hy]
  -- the far part of the kernel
  set H : Space d × Space d → ℝ := fun p ↦ (1 - χ p.2) * quotientKernel d p.1 p.2
  have hH : ContinuousOn H (Q ×ˢ closedBall 0 1) :=
    continuousOn_cut_mul_kernel_prod hd hχc hQb hVo hQV hV0
  have hunif : ∀ᶠ n in (U : Filter ℕ), ∀ x ∈ Q, ∫ y, H (x, y) * h n y ≤ 1 - δ + δ / 4 :=
    eventually_forall_integral_mul_le hhc hh0 hhs hM hw hQ hH hfar (by positivity)
  obtain ⟨r, hr1, hQr⟩ : ∃ r < 1, Q ⊆ ball (0 : Space d) r := by
    rcases Q.eq_empty_or_nonempty with hQe | -
    · exact ⟨0, one_pos, hQe ▸ empty_subset _⟩
    · exact exists_lt_subset_ball hQ.isClosed hQb
  -- the bound for each large `n`
  have hcap : ∀ᶠ n in (U : Filter ℕ), capacity E ≤
      ENNReal.ofReal (2 * newtonConst d / δ * ∫ y, χ y / (1 - ‖y‖) * h n y) := by
    have hGu : ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : Space d) r,
        dist (v x) (∫ y, ballGreenKernel d x y * f n y) < δ / 4 :=
      Metric.tendstoUniformlyOn_iff.1 (hlim r hr1) _ (by positivity)
    filter_upwards [hunif, hGu.filter_mono hU] with n hn hGn
    set g : Space d → ℝ := fun y ↦ χ y * f n y
    have hg : Continuous g := hχ.mul (hf n)
    have hg0 : ∀ y, 0 ≤ g y := fun y ↦ mul_nonneg (hχ0 y) (hf0 n y)
    have hgs : tsupport g ⊆ ball 0 1 := (tsupport_mul_subset_right).trans (hsupp n)
    have hgh : ∫ y, χ y / (1 - ‖y‖) * h n y = ∫ y, g y := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy1 : ‖y‖ < 1
      · have : 1 - ‖y‖ ≠ 0 := by linarith
        simp only [hh, g]
        field_simp
      · simp [hh, g, hout n y (not_lt.1 hy1)]
    have hpot : ∀ x ∈ E, δ / 2 ≤ ∫ y, ballGreenKernel d x y * g y := by
      intro x hx
      have hxQ := hEQ hx
      have h1 := hGn x (ball_subset_closedBall (hQr hxQ))
      rw [Real.dist_eq] at h1
      have hHh : Integrable fun y ↦ H (x, y) * h n y := by
        have hon : IntegrableOn (fun y ↦ H (x, y) * h n y) (closedBall 0 1) :=
          ((hH.comp (Continuous.prodMk_right x).continuousOn fun y hy ↦ ⟨hxQ, hy⟩).mul
            (hhc n).continuousOn).integrableOn_compact (isCompact_closedBall 0 1)
        exact hon.integrable_of_forall_notMem_eq_zero fun y hy ↦ by
          simp [hhs n y (le_of_lt (by simpa using hy))]
      have h2 : ∫ y, ballGreenKernel d x y * f n y =
          (∫ y, ballGreenKernel d x y * g y) + ∫ y, H (x, y) * h n y := by
        rw [← integral_add (integrable_green_mul hd hg hg0 hgs (hQ1 x hxQ)) hHh]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        have : quotientKernel d x y * h n y = ballGreenKernel d x y * f n y :=
          quotientKernel_mul_density (hout n y)
        simp only [H, g]
        linear_combination (χ y - 1) * this
      linarith [(abs_le.1 h1.le).2, hn x hxQ, hE x hx]
    refine (capacity_le_of_le_greenPotential hd hg hg0 hgs (by positivity) hpot).trans_eq
      (congrArg _ ?_)
    rw [hgh]
    ring
  -- pass to the limit
  exact ge_of_tendsto
    (ENNReal.tendsto_ofReal ((hw _ (continuousOn_div_one_sub_norm hχ hχs)).const_mul _)) hcap

/-- If Green potentials of nonnegative densities converge to `v`, locally uniformly in the ball,
then `v` has a limit measure. -/
theorem exists_isLimitMeasure (hd : 3 ≤ d) {f : ℕ → Space d → ℝ} (hf : ∀ n, Continuous (f n))
    (hf0 : ∀ n y, 0 ≤ f n y) (hsupp : ∀ n, tsupport (f n) ⊆ ball 0 1)
    (hlim : ∀ r < 1, TendstoUniformlyOn (fun n x ↦ ∫ y, ballGreenKernel d x y * f n y) v atTop
      (closedBall 0 r)) :
    ∃ Λ : Measure (Space d), IsLimitMeasure v Λ := by
  have : NeZero d := ⟨by omega⟩
  have hout : ∀ n y, 1 ≤ ‖y‖ → f n y = 0 := fun n _ ↦ eq_zero_of_one_le_norm (hsupp n)
  have hG0 : ∀ x : Space d, ‖x‖ < 1 → ∀ n, ∀ᵐ y, 0 ≤ ballGreenKernel d x y * f n y := by
    intro x hx n
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) x)] with y hy
    by_cases hy1 : ‖y‖ < 1
    · exact mul_nonneg (ballGreenKernel_pos (by omega) hx hy1 hy).le (hf0 n y)
    · simp [hout n y (not_lt.1 hy1)]
  have hv : ∀ x : Space d, ‖x‖ < 1 →
      Tendsto (fun n ↦ ∫ y, ballGreenKernel d x y * f n y) atTop (𝓝 (v x)) := fun x hx ↦
    (hlim ‖x‖ hx).tendsto_at (mem_closedBall_zero_iff.2 le_rfl)
  -- the densities and their masses
  set h : ℕ → Space d → ℝ := fun n y ↦ (1 - ‖y‖) * f n y
  have hhc : ∀ n, Continuous (h n) := fun n ↦ (continuous_const.sub continuous_norm).mul (hf n)
  have hh0 : ∀ n y, 0 ≤ h n y := fun n ↦ one_sub_norm_mul_nonneg (hf0 n) (hsupp n)
  have hhs : ∀ n y, 1 ≤ ‖y‖ → h n y = 0 := fun n y hy ↦ by simp [h, hout n y hy]
  obtain ⟨M, hM⟩ : ∃ M, ∀ n, ∫ y, h n y ≤ M := by
    obtain ⟨c, hc, hcG⟩ := exists_mul_one_sub_le_ballGreenKernel_zero hd
    have h00 : ‖(0 : Space d)‖ < 1 := by simp
    obtain ⟨B, hB⟩ := (hv 0 h00).bddAbove_range
    refine ⟨B / c, fun n ↦ (le_div_iff₀' hc).2 ?_⟩
    rw [← integral_const_mul]
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun y ↦ mul_nonneg hc.le (hh0 n y))
      (integrable_green_mul hd (hf n) (hf0 n) (hsupp n) h00) ?_) (hB (mem_range_self n))
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : Space d))] with y hy
    by_cases hy1 : ‖y‖ < 1
    · simp only [h, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcG y hy1 hy) (hf0 n y)
    · simp [h, hout n y (not_lt.1 hy1)]
  obtain ⟨Λ, U, hfin, hcar, hU, hw⟩ := exists_weak_limit hhc hh0 hhs hM
  have hKG : ∀ (x y : Space d) n, quotientKernel d x y * h n y = ballGreenKernel d x y * f n y :=
    fun x y n ↦ quotientKernel_mul_density (hout n y)
  refine ⟨Λ, hfin, hcar, ?_, ?_⟩
  · intro x hx ψ hψ hψ0 hψ1 hψx
    rw [mem_ball_zero_iff] at hx
    refine le_of_tendsto_of_tendsto (hw _ (continuousOn_cut_mul_kernel hd hψ hx hψx))
      ((hv x hx).mono_left hU) (Eventually.of_forall fun n ↦ ?_)
    have heq : ∀ y, ψ y * quotientKernel d x y * h n y =
        ψ y * (ballGreenKernel d x y * f n y) := fun y ↦ by rw [mul_assoc, hKG]
    simp only [heq]
    refine integral_mono_of_nonneg ?_ (integrable_green_mul hd (hf n) (hf0 n) (hsupp n) hx) ?_
    · filter_upwards [hG0 x hx n] with y hy using mul_nonneg (hψ0 y) hy
    · filter_upwards [hG0 x hx n] with y hy using mul_le_of_le_one_left hy (hψ1 y)
  · intro Q E χ δ hQ hEQ hQb hχ hχ0 _ hχs hχQ hδ hE hfar
    exact capacity_le_of_weak_limit hd hf hf0 hsupp hlim hM hU hw hQ hEQ hQb hχ hχ0 hχs hχQ hδ
      hE hfar

/-- If `v ≤ 1`, a limit measure of `v` has no atoms in the ball. -/
theorem IsLimitMeasure.measure_singleton (hd : 3 ≤ d) (hΛ : IsLimitMeasure v Λ)
    (h1 : ∀ x ∈ ball (0 : Space d) 1, v x ≤ 1) {x : Space d} (hx : x ∈ ball (0 : Space d) 1) :
    Λ {x} = 0 := by
  have : NeZero d := ⟨by omega⟩
  have := hΛ.isFiniteMeasure
  have hx1 := mem_ball_zero_iff.1 hx
  obtain ⟨c, hc, hcG⟩ := exists_mul_newtonianKernel_le hd one_pos
  have hbound : ∀ x' : Space d, x' ≠ x → ‖x' - x‖ ≤ (1 - ‖x‖) / 2 → ‖x' - x‖ ≤ 1 →
      Λ.real {x} ≤ ‖x' - x‖ / c := by
    intro x' hne hsmall hle1
    set t := ‖x' - x‖ with ht
    have ht0 : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hx'1 : ‖x'‖ < 1 := by
      have := norm_le_norm_add_norm_sub' x' x
      linarith
    set ψ : Space d → ℝ := fun y ↦ max 0 (1 - 2 * ‖y - x‖ / t)
    have hψ : Continuous ψ := by fun_prop
    have hψ0 : ∀ y, 0 ≤ ψ y := fun y ↦ le_max_left _ _
    have hψ1 : ∀ y, ψ y ≤ 1 := fun y ↦
      max_le zero_le_one (sub_le_self _ (div_nonneg (by positivity) ht0.le))
    have hψx : ψ x = 1 := by simp [ψ]
    have hψx' : ∀ᶠ y in 𝓝 x', ψ y = 0 := by
      filter_upwards [ball_mem_nhds x' (half_pos ht0)] with y hy
      rw [mem_ball, dist_eq_norm] at hy
      have h1 := norm_sub_le_norm_sub_add_norm_sub x' y x
      rw [← ht, norm_sub_rev x' y] at h1
      refine max_eq_left (sub_nonpos.2 ((one_le_div ht0).2 ?_))
      linarith
    have h0 := mul_quotientKernel_nonneg hd hψ0 hx'1 hψx'
    have hi : Integrable (fun y ↦ ψ y * quotientKernel d x' y) Λ :=
      integrable_of_continuousOn_ball hΛ.compl_closedBall
        (continuousOn_cut_mul_kernel hd hψ hx'1 hψx')
    have h2 : Λ.real {x} * quotientKernel d x' x ≤ 1 := by
      calc Λ.real {x} * quotientKernel d x' x
          = ∫ y in {x}, ψ y * quotientKernel d x' y ∂Λ := by
            rw [integral_singleton, hψx, one_mul, smul_eq_mul]
        _ ≤ ∫ y, ψ y * quotientKernel d x' y ∂Λ := setIntegral_le_integral hi (ae_of_all _ h0)
        _ ≤ v x' := hΛ.integral_le x' (mem_ball_zero_iff.2 hx'1) ψ hψ hψ0 hψ1 hψx'
        _ ≤ 1 := h1 x' (mem_ball_zero_iff.2 hx'1)
    have h3 : c / t ≤ quotientKernel d x' x := by
      have h4 := hcG x' x hx'1 hx1 hne (by
        have := norm_le_norm_add_norm_sub' x' x
        linarith) (by linarith)
      rw [← ht] at h4
      have hG : 0 ≤ ballGreenKernel d x' x := (ballGreenKernel_pos (by omega) hx'1 hx1 hne.symm).le
      have htp : t ^ (d - 2) ≤ t := pow_le_of_le_one ht0.le hle1 (by omega)
      rw [quotientKernel, ite_eq_left hx1]
      calc c / t ≤ c * (t ^ (d - 2))⁻¹ := by
            rw [div_eq_mul_inv]
            gcongr
        _ ≤ ballGreenKernel d x' x := h4
        _ ≤ _ := le_div_self hG (by linarith) (by linarith [norm_nonneg x])
    rw [le_div_iff₀ hc]
    have h5 := (mul_le_mul_of_nonneg_left h3 measureReal_nonneg).trans h2
    rwa [mul_div_assoc', div_le_one ht0] at h5
  have hlim : Tendsto (fun x' : Space d ↦ ‖x' - x‖ / c) (𝓝[≠] x) (𝓝 0) := by
    have h : Continuous fun x' : Space d ↦ ‖x' - x‖ / c := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using h.tendsto x)
  have h0 : Λ.real {x} ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    have hr : 0 < min ((1 - ‖x‖) / 2) 1 := lt_min (by linarith) one_pos
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)]
      with x' hne hx'
    rw [mem_ball, dist_eq_norm] at hx'
    exact hbound x' hne (hx'.le.trans (min_le_left _ _)) (hx'.le.trans (min_le_right _ _))
  exact (measureReal_eq_zero_iff).1 (le_antisymm h0 measureReal_nonneg)

end PD
