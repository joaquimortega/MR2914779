/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Defs
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Superharmonic functions and the harmonic measure of a closed set

Calculus of `PD.SuperharmonicOn`; the comparison principle (`PD.SuperharmonicOn.le_of_frontier`,
and `PD.IsSupersolution.le_of_frontier` for a harmonic function and an upper function on `W \ A`);
elementary properties of `PD.harmonicMeasure`; and two facts for arbitrary closed sets: whether the
harmonic measure is less than `1` does not depend on the base point in a connected open set
(`PD.harmonicMeasure_lt_one_of_isPreconnected`), and an avoidable set has harmonic measure
arbitrarily close to `0` at some points (`PD.exists_harmonicMeasure_lt`).

## Provenance

Copied from `UnavoidableBalls/Superharmonic.lean` of the formalization of MR2297888 (T. Carroll,
J. Ortega-Cerdà, *Configurations of balls in Euclidean space that Brownian motion cannot avoid*;
same author of the formalization, Apache-2.0), with another namespace.

## Implementation notes

The continuity of the Poisson modification follows the private lemma `continuousOn_ballLift` of
`TauCeti/Analysis/PDE/Perron/Basic.lean` (Apache-2.0). Declarations are ordered by dependency:
`SuperharmonicOn.sum` comes after `add`, and `harmonicMeasure_le` before `harmonicMeasure_le_one`.
-/

@[expose] public noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace PD

variable {d : ℕ} {D A B U V : Set (Space d)} {u v w h : Space d → ℝ} {p q x : Space d}

/-! ### Superharmonic functions -/

/-- Small closed balls around a point of an open set lie in the set. -/
private lemma eventually_pos_closedBall_subset (hU : IsOpen U) (hx : x ∈ U) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ closedBall x s ⊆ U :=
  eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (eventually_closedBall_subset (hU.mem_nhds hx)))

/-- A continuous function on `U` is integrable on the balls whose closure lies in `U`. -/
private lemma integrableOn_ball {s : ℝ} (hv : ContinuousOn v U) (hs : closedBall x s ⊆ U) :
    IntegrableOn v (ball x s) :=
  ((hv.mono hs).integrableOn_compact (isCompact_closedBall x s)).mono_set ball_subset_closedBall

/-- The average of a constant over a ball. -/
private lemma setAverage_ball_const {s : ℝ} (hs : 0 < s) (x : Space d) (a : ℝ) :
    ⨍ _ in ball x s, a = a :=
  setAverage_const (measure_ball_pos volume x hs).ne' measure_ball_lt_top.ne a

/-- Averages over a ball are monotone. -/
private lemma setAverage_ball_mono {s : ℝ} (hv : IntegrableOn v (ball x s))
    (hw : IntegrableOn w (ball x s)) (h : ∀ y ∈ ball x s, v y ≤ w y) :
    ⨍ y in ball x s, v y ≤ ⨍ y in ball x s, w y := by
  rw [setAverage_eq, setAverage_eq]
  exact smul_le_smul_of_nonneg_left (setIntegral_mono_on hv hw measurableSet_ball h)
    (inv_nonneg.2 measureReal_nonneg)

/-- Constants are superharmonic. -/
theorem superharmonicOn_const (a : ℝ) (U : Set (Space d)) :
    SuperharmonicOn (fun _ ↦ a) U := by
  refine ⟨continuousOn_const, fun x _ ↦ ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (setAverage_ball_const hs x a).le

/-- A superharmonic function is superharmonic on every smaller set. -/
theorem SuperharmonicOn.mono (hv : SuperharmonicOn v U) (h : V ⊆ U) : SuperharmonicOn v V :=
  ⟨hv.continuousOn.mono h, fun x hx ↦ hv.setAverage_le x (h hx)⟩

/-- Superharmonicity is a local property. -/
theorem SuperharmonicOn.union (hv : SuperharmonicOn v U) (hw : SuperharmonicOn v V)
    (hU : IsOpen U) (hV : IsOpen V) : SuperharmonicOn v (U ∪ V) := by
  refine ⟨hv.continuousOn.union_of_isOpen hw.continuousOn hU hV, fun x hx ↦ ?_⟩
  exact hx.elim (hv.setAverage_le x) (hw.setAverage_le x)

/-- Superharmonicity on an open set depends only on the values there. -/
theorem SuperharmonicOn.congr (hv : SuperharmonicOn v U) (hU : IsOpen U) (h : EqOn w v U) :
    SuperharmonicOn w U := by
  refine ⟨hv.continuousOn.congr h, fun x hx ↦ ?_⟩
  filter_upwards [hv.setAverage_le x hx, eventually_pos_closedBall_subset hU hx] with s hs hsU
  rw [h hx, setAverage_congr_fun measurableSet_ball
    (ae_of_all _ fun y hy ↦ h (hsU.2 (ball_subset_closedBall hy)))]
  exact hs

/-- The sum of two superharmonic functions on an open set is superharmonic. -/
theorem SuperharmonicOn.add (hv : SuperharmonicOn v U) (hw : SuperharmonicOn w U)
    (hU : IsOpen U) : SuperharmonicOn (fun x ↦ v x + w x) U := by
  refine ⟨hv.continuousOn.add hw.continuousOn, fun x hx ↦ ?_⟩
  filter_upwards [hv.setAverage_le x hx, hw.setAverage_le x hx,
    eventually_pos_closedBall_subset hU hx] with s h1 h2 hs
  rw [setAverage_eq] at h1 h2 ⊢
  rw [integral_add (integrableOn_ball hv.continuousOn hs.2)
    (integrableOn_ball hw.continuousOn hs.2), smul_add]
  exact add_le_add h1 h2

/-- A nonnegative multiple of a superharmonic function is superharmonic. -/
theorem SuperharmonicOn.const_mul (hv : SuperharmonicOn v U) {a : ℝ} (ha : 0 ≤ a) :
    SuperharmonicOn (fun x ↦ a * v x) U := by
  refine ⟨continuousOn_const.mul hv.continuousOn, fun x hx ↦ ?_⟩
  filter_upwards [hv.setAverage_le x hx] with s hs
  rw [average_const_mul]
  exact mul_le_mul_of_nonneg_left hs ha

/-- A finite sum of superharmonic functions on an open set is superharmonic. -/
theorem SuperharmonicOn.sum {ι : Type*} {f : ι → Space d → ℝ} (I : Finset ι)
    (hf : ∀ i ∈ I, SuperharmonicOn (f i) U) (hU : IsOpen U) :
    SuperharmonicOn (fun x ↦ ∑ i ∈ I, f i x) U := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using superharmonicOn_const 0 U
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i I)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hU

/-- A superharmonic function plus a constant is superharmonic. -/
theorem SuperharmonicOn.add_const (hv : SuperharmonicOn v U) (hU : IsOpen U) (a : ℝ) :
    SuperharmonicOn (fun x ↦ v x + a) U :=
  hv.add (superharmonicOn_const a U) hU

/-- The minimum of two superharmonic functions on an open set is superharmonic. -/
theorem SuperharmonicOn.min (hv : SuperharmonicOn v U) (hw : SuperharmonicOn w U)
    (hU : IsOpen U) : SuperharmonicOn (fun x ↦ min (v x) (w x)) U := by
  have hc : ContinuousOn (fun x ↦ Min.min (v x) (w x)) U := fun y hy ↦
    (hv.continuousOn y hy).min (hw.continuousOn y hy)
  refine ⟨hc, fun x hx ↦ ?_⟩
  filter_upwards [hv.setAverage_le x hx, hw.setAverage_le x hx,
    eventually_pos_closedBall_subset hU hx] with s h1 h2 hs
  have hm := integrableOn_ball hc hs.2
  exact le_min
    ((setAverage_ball_mono hm (integrableOn_ball hv.continuousOn hs.2)
      fun y _ ↦ min_le_left _ _).trans h1)
    ((setAverage_ball_mono hm (integrableOn_ball hw.continuousOn hs.2)
      fun y _ ↦ min_le_right _ _).trans h2)

/-- Harmonic functions are superharmonic. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.superharmonicOn (hh : HarmonicOnNhd h U) :
    SuperharmonicOn h U := by
  refine ⟨hh.continuousOn, fun x hx ↦ ?_⟩
  have hopen := isOpen_setOfPred_harmonicAt (f := h)
  filter_upwards [eventually_pos_closedBall_subset hopen (hh x hx)] with s hs
  exact (HarmonicOnNhd.setAverage_ball_eq (fun y hy ↦ hs.2 hy) hs.1).le

/-- The negative of a superharmonic function is subharmonic in the sense of Tau Ceti. -/
theorem SuperharmonicOn.subharmonicOn_neg (hv : SuperharmonicOn v U) :
    TauCeti.SubharmonicOn (-v) U := by
  refine ⟨hv.continuousOn.neg, fun x hx ↦ Eventually.frequently ?_⟩
  filter_upwards [hv.setAverage_le x hx] with s hs
  rw [show ⨍ y in ball x s, (-v) y = -⨍ y in ball x s, v y from integral_neg _]
  exact neg_le_neg hs

/-- **Comparison principle.** If `h` is harmonic and `v` superharmonic on the bounded open set `U`
and `h ≤ v` at the boundary, in the sense of limits, then `h ≤ v` on `U`. -/
theorem SuperharmonicOn.le_of_frontier (hd : d ≠ 0) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hv : SuperharmonicOn v U) (hh : HarmonicOnNhd h U)
    (hle : ∀ z ∈ frontier U, ∀ δ > 0, ∀ᶠ x in 𝓝[U] z, h x ≤ v x + δ) : ∀ x ∈ U, h x ≤ v x := by
  have : NeZero d := ⟨hd⟩
  exact TauCeti.SubharmonicOn.le_of_forall_frontier_eventually_le hU hb hh.subharmonicOn
    hv.subharmonicOn_neg hle

/-- Comparison principle for functions that are continuous at the boundary, from inside the set. -/
theorem SuperharmonicOn.le_of_frontier_of_continuousWithinAt (hd : d ≠ 0) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hv : SuperharmonicOn v U) (hh : HarmonicOnNhd h U)
    (hhc : ∀ z ∈ frontier U, ContinuousWithinAt h U z)
    (hvc : ∀ z ∈ frontier U, ContinuousWithinAt v U z) (hle : ∀ z ∈ frontier U, h z ≤ v z) :
    ∀ x ∈ U, h x ≤ v x := by
  refine hv.le_of_frontier hd hU hb hh fun z hz δ hδ ↦ ?_
  have hlt : h z - v z < δ := by linarith [hle z hz]
  filter_upwards [((hhc z hz).sub (hvc z hz)).eventually_lt_const hlt] with x hx
  exact (sub_lt_iff_lt_add'.1 hx).le

/-- For a convergent series of nonnegative superharmonic functions on `ℝᵈ`, every sphere around the
origin has a point at which all finite partial sums are at most the sum of the series at the
origin. -/
theorem exists_mem_sphere_forall_sum_le {ι : Type*} (hd : d ≠ 0) {k : ι → Space d → ℝ}
    (hk : ∀ n, SuperharmonicOn (k n) univ) (hk0 : ∀ n x, 0 ≤ k n x)
    (hs : Summable fun n ↦ k n 0) {T : ℝ} (hT : 0 < T) :
    ∃ x ∈ sphere (0 : Space d) T, ∀ G : Finset ι, ∑ n ∈ G, k n x ≤ ∑' n, k n 0 := by
  classical
  have hcont : ∀ G : Finset ι, Continuous fun x ↦ ∑ n ∈ G, k n x := fun G ↦
    continuous_finsetSum _ fun n _ ↦ continuousOn_univ.1 (hk n).continuousOn
  set Z : Finset ι → Set (Space d) := fun G ↦ sphere 0 T ∩ {x | ∑ n ∈ G, k n x ≤ ∑' n, k n 0}
  have hZclosed : ∀ G, IsClosed (Z G) := fun G ↦
    isClosed_sphere.inter (isClosed_le (hcont G) continuous_const)
  have hZne : ∀ G, (Z G).Nonempty := by
    intro G
    have : Nontrivial (Space d) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
    -- the minimum of the partial sum on the sphere is at most its value at the origin
    obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : Space d) T).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hT.le) (hcont G).continuousOn
    refine ⟨z, hz, le_trans ?_ (hs.sum_le_tsum G fun n _ ↦ hk0 n 0)⟩
    refine ((SuperharmonicOn.sum G (fun n _ ↦ hk n) isOpen_univ).mono
      (subset_univ _)).le_of_frontier_of_continuousWithinAt hd isOpen_ball isBounded_ball
      (fun x _ ↦ harmonicAt_const _) (fun _ _ ↦ continuousWithinAt_const)
      (fun y _ ↦ (hcont G).continuousWithinAt) (fun y hy ↦ ?_) 0 (mem_ball_self hT)
    exact hmin (frontier_ball_subset_sphere hy)
  have hZmono : ∀ G G' : Finset ι, G ⊆ G' → Z G' ⊆ Z G := fun G G' h x hx ↦
    ⟨hx.1, (Finset.sum_le_sum_of_subset_of_nonneg h fun n _ _ ↦ hk0 n x).trans hx.2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z
    (fun G₁ G₂ ↦ ⟨G₁ ∪ G₂, hZmono _ _ Finset.subset_union_left,
      hZmono _ _ Finset.subset_union_right⟩) hZne
    (fun G ↦ (isCompact_sphere _ _).of_isClosed_subset (hZclosed G) inter_subset_left) hZclosed
  rw [mem_iInter] at hx
  exact ⟨x, (hx ∅).1, fun G ↦ (hx G).2⟩

/-- Poisson modification: a superharmonic function `v ≤ 1` on `U`, with `v < 1` at one point of a
closed ball in `U`, lies above a superharmonic function that is less than `1` in the open ball and
agrees with `v` outside the ball. -/
theorem SuperharmonicOn.exists_lift (hd : d ≠ 0) (hU : IsOpen U) (hv : SuperharmonicOn v U)
    (hv1 : ∀ x ∈ U, v x ≤ 1) {s : ℝ} (hs : closedBall x s ⊆ U) (hp : p ∈ ball x s)
    (hvp : v p < 1) :
    ∃ w, SuperharmonicOn w U ∧ (∀ y ∈ U, w y ≤ v y) ∧ EqOn w v (ball x s)ᶜ ∧
      (∀ m : ℝ, (∀ y ∈ U, m ≤ v y) → ∀ y ∈ U, m ≤ w y) ∧ ∀ y ∈ ball x s, w y < 1 := by
  classical
  have hs0 : 0 < s := dist_nonneg.trans_lt hp
  have hBU : ball x s ⊆ U := ball_subset_closedBall.trans hs
  obtain ⟨H, hH, hHc, hHv⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (c := x) (r := s) (hv.continuousOn.mono (sphere_subset_closedBall.trans hs))
  set w := (ball x s).piecewise H v
  have hwin : EqOn w H (ball x s) := piecewise_eqOn _ _ _
  have hwout : EqOn w v (ball x s)ᶜ := piecewise_eqOn_compl _ _ _
  -- the boundary behaviour of `H`
  have hbdry : ∀ z ∈ frontier (ball x s), ∀ f : Space d → ℝ, ContinuousOn f (closedBall x s) →
      ∀ δ > 0, f z = 0 → ∀ᶠ y in 𝓝[ball x s] z, |f y| < δ := by
    intro z hz f hf δ hδ hfz
    rw [frontier_ball x hs0.ne'] at hz
    have h := (hf z (sphere_subset_closedBall hz)).mono ball_subset_closedBall
    have := Metric.tendsto_nhds.1 h δ hδ
    simpa [hfz, Real.dist_eq] using this
  have hHle : ∀ y ∈ ball x s, H y ≤ v y := by
    refine (hv.mono hBU).le_of_frontier hd isOpen_ball isBounded_ball hH fun z hz δ hδ ↦ ?_
    have hz' : z ∈ sphere x s := frontier_ball x hs0.ne' ▸ hz
    filter_upwards [hbdry z hz (fun y ↦ H y - v y) (hHc.sub (hv.continuousOn.mono hs)) δ hδ
      (by simp [hHv hz'])] with y hy
    linarith [(abs_lt.1 hy).2]
  have hle : ∀ y ∈ U, w y ≤ v y := by
    intro y _
    by_cases hy : y ∈ ball x s
    · exact (hwin hy).trans_le (hHle y hy)
    · exact (hwout hy).le
  have hwc : ContinuousOn w U := by
    refine ContinuousOn.piecewise (fun y hy ↦ ?_) (hHc.mono ?_)
      (hv.continuousOn.mono inter_subset_left)
    · rw [frontier_ball x hs0.ne'] at hy
      exact hHv hy.2
    · rw [closure_ball x hs0.ne']
      exact inter_subset_right
  refine ⟨w, ⟨hwc, fun y hy ↦ ?_⟩, hle, hwout, fun m hm y hy ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hyb : y ∈ ball x s
    · filter_upwards [eventually_pos_closedBall_subset isOpen_ball hyb] with t ht
      rw [setAverage_congr_fun measurableSet_ball
        (ae_of_all _ fun z hz ↦ hwin (ht.2 (ball_subset_closedBall hz))), hwin hyb]
      exact (HarmonicOnNhd.setAverage_ball_eq (fun z hz ↦ hH z (ht.2 hz)) ht.1).le
    · filter_upwards [hv.setAverage_le y hy, eventually_pos_closedBall_subset hU hy] with t h1 ht
      rw [hwout hyb]
      exact (setAverage_ball_mono (integrableOn_ball hwc ht.2)
        (integrableOn_ball hv.continuousOn ht.2)
        fun z hz ↦ hle z (ht.2 (ball_subset_closedBall hz))).trans h1
  · by_cases hyb : y ∈ ball x s
    swap
    · exact (hm y hy).trans_eq (hwout hyb).symm
    rw [hwin hyb]
    refine (hH.superharmonicOn).le_of_frontier hd isOpen_ball isBounded_ball
      (harmonicOnNhd_const m) (fun z hz δ hδ ↦ ?_) y hyb
    have hz' : z ∈ sphere x s := frontier_ball x hs0.ne' ▸ hz
    filter_upwards [hbdry z hz (fun y ↦ H y - H z) (hHc.sub continuousOn_const) δ hδ
      (sub_self _)] with t ht
    have := hm z (hs (sphere_subset_closedBall hz'))
    rw [← hHv hz'] at this
    linarith [(abs_lt.1 ht).1]
  · have hH1 : ∀ z ∈ ball x s, H z ≤ 1 := fun z hz ↦ (hHle z hz).trans (hv1 z (hBU hz))
    rw [hwin hy]
    refine (hH1 y hy).lt_of_ne fun hy1 ↦ ?_
    have hmax : IsMaxOn H (ball x s) y := fun z hz ↦ (hH1 z hz).trans_eq hy1.symm
    have hconst := TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen isOpen_ball hy
      (convex_ball x s).isPreconnected hH hmax hp
    rw [Function.const_apply, hy1] at hconst
    linarith [hHle p hp]

/-! ### Upper functions and harmonic measure -/

/-- The constant `1` is an upper function. -/
theorem isSupersolution_one (D A : Set (Space d)) :
    IsSupersolution D A (fun _ ↦ 1) := by
  refine ⟨superharmonicOn_const 1 _, fun _ _ ↦ zero_le_one, fun _ _ δ hδ ↦ ?_⟩
  exact Eventually.of_forall fun _ ↦ sub_le_self 1 hδ.le

/-- The minimum of an upper function and `1` is an upper function. -/
theorem IsSupersolution.min_one (hv : IsSupersolution D A v) (hU : IsOpen (D \ A)) :
    IsSupersolution D A (fun x ↦ min (v x) 1) := by
  refine ⟨hv.superharmonicOn.min (superharmonicOn_const 1 _) hU,
    fun x hx ↦ le_min (hv.nonneg x hx) zero_le_one, fun ξ hξ δ hδ ↦ ?_⟩
  filter_upwards [hv.boundary ξ hξ δ hδ] with x hx
  exact le_min hx (sub_le_self 1 hδ.le)

/-- The sum of upper functions for `A` and `B` is an upper function for `A ∪ B`. -/
theorem IsSupersolution.add_union (hv : IsSupersolution D A v) (hw : IsSupersolution D B w)
    (hU : IsOpen (D \ (A ∪ B))) : IsSupersolution D (A ∪ B) (fun x ↦ v x + w x) := by
  have hA : D \ (A ∪ B) ⊆ D \ A := sdiff_subset_sdiff_right subset_union_left
  have hB : D \ (A ∪ B) ⊆ D \ B := sdiff_subset_sdiff_right subset_union_right
  refine ⟨(hv.superharmonicOn.mono hA).add (hw.superharmonicOn.mono hB) hU,
    fun x hx ↦ add_nonneg (hv.nonneg x (hA hx)) (hw.nonneg x (hB hx)), fun ξ hξ δ hδ ↦ ?_⟩
  rcases hξ with hξ | hξ
  · filter_upwards [(hv.boundary ξ hξ δ hδ).filter_mono (nhdsWithin_mono ξ hA),
      self_mem_nhdsWithin] with x h1 h2
    linarith [hw.nonneg x (hB h2)]
  · filter_upwards [(hw.boundary ξ hξ δ hδ).filter_mono (nhdsWithin_mono ξ hB),
      self_mem_nhdsWithin] with x h1 h2
    linarith [hv.nonneg x (hA h2)]

/-- An upper function for `A` in `D` is continuous at the points of `D \ A`. -/
theorem IsSupersolution.continuousAt (hv : IsSupersolution D A v) (hU : IsOpen (D \ A))
    (hx : x ∈ D \ A) : ContinuousAt v x :=
  hv.superharmonicOn.continuousOn.continuousAt (hU.mem_nhds hx)

/-- **Comparison with an upper function.** Let `v` be an upper function for `A` in `D`, let `W ⊆ D`
be open and bounded, and let `h` be harmonic on `W \ A`. If `h ≤ 1` at the points of `A` and `h ≤ v`
at the points of the boundary of `W` outside `A`, in the sense of limits, then `h ≤ v` on
`W \ A`. -/
theorem IsSupersolution.le_of_frontier {W : Set (Space d)} (hd : d ≠ 0) (hA : IsClosed A)
    (hW : IsOpen W) (hb : Bornology.IsBounded W) (hWD : W ⊆ D) (hv : IsSupersolution D A v)
    (hh : HarmonicOnNhd h (W \ A))
    (h1 : ∀ z ∈ frontier (W \ A), z ∈ A → ∀ δ > 0, ∀ᶠ y in 𝓝[W \ A] z, h y ≤ 1 + δ)
    (h2 : ∀ z ∈ frontier W, z ∉ A → ∀ δ > 0, ∀ᶠ y in 𝓝[W \ A] z, h y ≤ v y + δ) :
    ∀ x ∈ W \ A, h x ≤ v x := by
  have hU : IsOpen (W \ A) := hW.sdiff hA
  have hsub : W \ A ⊆ D \ A := sdiff_subset_sdiff_left hWD
  refine (hv.superharmonicOn.mono hsub).le_of_frontier hd hU (hb.subset sdiff_subset) hh
    fun z hz δ hδ ↦ ?_
  by_cases hzA : z ∈ A
  · filter_upwards [nhdsWithin_mono z hsub (hv.boundary z hzA (δ / 2) (half_pos hδ)),
      h1 z hz hzA (δ / 2) (half_pos hδ)] with y hy1 hy2
    linarith
  · rw [hU.frontier_eq] at hz
    refine h2 z ?_ hzA δ hδ
    rw [hW.frontier_eq]
    exact ⟨closure_mono sdiff_subset hz.1, fun h ↦ hz.2 ⟨h, hzA⟩⟩

/-- The values at `x` of the upper functions are bounded below. -/
private lemma bddBelow_values (hx : x ∈ D \ A) :
    BddBelow {t : ℝ | ∃ v, IsSupersolution D A v ∧ v x = t} :=
  ⟨0, fun _ ⟨_, hv, h⟩ ↦ h ▸ hv.nonneg x hx⟩

/-- The harmonic measure of `A` is `1` at the points of `A`. -/
theorem harmonicMeasure_of_mem (hx : x ∈ A) : harmonicMeasure D A x = 1 :=
  ite_eq_left hx

/-- The harmonic measure is nonnegative. -/
theorem harmonicMeasure_nonneg (hx : x ∈ D ∪ A) : 0 ≤ harmonicMeasure D A x := by
  by_cases hxA : x ∈ A
  · rw [harmonicMeasure_of_mem hxA]
    exact zero_le_one
  rw [harmonicMeasure, ite_eq_right hxA]
  exact Real.sInf_nonneg fun _ ⟨_, hv, h⟩ ↦ h ▸ hv.nonneg x ⟨hx.resolve_right hxA, hxA⟩

/-- The harmonic measure is at most every upper function. -/
theorem harmonicMeasure_le (hv : IsSupersolution D A v) (hx : x ∈ D \ A) :
    harmonicMeasure D A x ≤ v x := by
  rw [harmonicMeasure, ite_eq_right hx.2]
  exact csInf_le (bddBelow_values hx) ⟨v, hv, rfl⟩

/-- The harmonic measure is at most `1`. -/
theorem harmonicMeasure_le_one (hx : x ∈ D ∪ A) :
    harmonicMeasure D A x ≤ 1 := by
  by_cases hxA : x ∈ A
  · rw [harmonicMeasure_of_mem hxA]
  exact harmonicMeasure_le (isSupersolution_one D A) ⟨hx.resolve_right hxA, hxA⟩

/-- A lower bound for the values at `x` of all upper functions is a lower bound for the harmonic
measure. -/
theorem le_harmonicMeasure (hx : x ∈ D \ A) {t : ℝ}
    (h : ∀ v, IsSupersolution D A v → t ≤ v x) : t ≤ harmonicMeasure D A x := by
  rw [harmonicMeasure, ite_eq_right hx.2]
  exact le_csInf ⟨1, _, isSupersolution_one D A, rfl⟩ fun _ ⟨v, hv, hvt⟩ ↦ hvt ▸ h v hv

/-- If the harmonic measure at `x` is less than `t`, then so is the value at `x` of some upper
function. -/
theorem exists_isSupersolution_lt (hx : x ∈ D \ A) {t : ℝ}
    (h : harmonicMeasure D A x < t) : ∃ v, IsSupersolution D A v ∧ v x < t := by
  rw [harmonicMeasure, ite_eq_right hx.2] at h
  obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (show {t : ℝ | ∃ v, IsSupersolution D A v ∧ v x = t}.Nonempty from
      ⟨1, _, isSupersolution_one D A, rfl⟩) h
  exact ⟨v, hv, hlt⟩

/-- By the maximum principle, in a connected open set the harmonic measure is less than `1` at
every point if it is less than `1` at one point. -/
theorem harmonicMeasure_lt_one_of_isPreconnected (hd : d ≠ 0) (hU : IsOpen (D \ A))
    (hc : IsPreconnected (D \ A)) (hp : p ∈ D \ A) (hq : q ∈ D \ A)
    (h : harmonicMeasure D A p < 1) : harmonicMeasure D A q < 1 := by
  set G := {x | x ∈ D \ A ∧ ∃ v, IsSupersolution D A v ∧ v x < 1}
  have hGo : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun y ⟨hy, v, hv, hvy⟩ ↦ ?_
    filter_upwards [hU.mem_nhds hy,
      (hv.continuousAt hU hy).eventually_lt_const hvy] with z hz hvz
    exact ⟨hz, v, hv, hvz⟩
  have hHo : IsOpen ((D \ A) \ G) := by
    refine Metric.isOpen_iff.2 fun y ⟨hy, hyG⟩ ↦ ?_
    obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hy)
    refine ⟨ε, hε, fun z hz ↦ ⟨hεU (ball_subset_closedBall hz), fun ⟨_, v, hv, hvz⟩ ↦ hyG ?_⟩⟩
    have hv' := hv.min_one hU
    obtain ⟨w, hw, -, hwout, hwm, hw1⟩ := hv'.superharmonicOn.exists_lift hd hU
      (fun _ _ ↦ min_le_right _ _) hεU hz (min_lt_of_left_lt hvz)
    refine ⟨hy, w, ⟨hw, hwm 0 hv'.nonneg, fun ξ hξ δ hδ ↦ ?_⟩, hw1 y (mem_ball_self hε)⟩
    have hξε : ξ ∉ closedBall y ε := fun h ↦ (hεU h).2 hξ
    filter_upwards [hv'.boundary ξ hξ δ hδ,
      mem_nhdsWithin_of_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds hξε)] with t h1 h2
    rwa [hwout fun h ↦ h2 (ball_subset_closedBall h)]
  have hsub : D \ A ⊆ G := by
    refine hc.subset_left_of_subset_union hGo hHo disjoint_sdiff_right (fun y hy ↦ ?_)
      ⟨p, hp, hp, exists_isSupersolution_lt hp h⟩
    by_cases hyG : y ∈ G
    exacts [Or.inl hyG, Or.inr ⟨hy, hyG⟩]
  obtain ⟨-, v, hv, hvq⟩ := hsub hq
  exact (harmonicMeasure_le hv hq).trans_lt hvq

/-- If the harmonic measure is less than `1` at some point, then its infimum is `0` (p. 233: "but
`inf u = 0`"). -/
theorem exists_harmonicMeasure_lt (hU : IsOpen (D \ A)) (hp : p ∈ D \ A)
    (h : harmonicMeasure D A p < 1) {η : ℝ} (hη : 0 < η) :
    ∃ q ∈ D \ A, harmonicMeasure D A q < η := by
  by_contra! hge
  set S := harmonicMeasure D A '' (D \ A)
  set m := sInf S
  have hSb : BddBelow S := ⟨η, fun _ ⟨q, hq, h⟩ ↦ h ▸ hge q hq⟩
  have hηm : η ≤ m := le_csInf ⟨_, p, hp, rfl⟩ fun _ ⟨q, hq, h⟩ ↦ h ▸ hge q hq
  have hm0 : 0 < m := hη.trans_le hηm
  have hm1 : 0 < 1 - m := sub_pos.2 ((csInf_le hSb (mem_image_of_mem _ hp)).trans_lt h)
  have key : ∀ x ∈ D \ A, m + (1 - m) * harmonicMeasure D A x ≤ harmonicMeasure D A x := by
    intro x hx
    refine le_harmonicMeasure hx fun v hv ↦ ?_
    have hmv : ∀ y ∈ D \ A, m ≤ v y := fun y hy ↦
      (csInf_le hSb (mem_image_of_mem _ hy)).trans (harmonicMeasure_le hv hy)
    have hv' : IsSupersolution D A (fun y ↦ (1 - m)⁻¹ * (v y + -m)) := by
      refine ⟨(hv.superharmonicOn.add_const hU (-m)).const_mul (inv_nonneg.2 hm1.le),
        fun y hy ↦ mul_nonneg (inv_nonneg.2 hm1.le) (by linarith [hmv y hy]),
        fun ξ hξ δ hδ ↦ ?_⟩
      filter_upwards [hv.boundary ξ hξ _ (mul_pos hδ hm1)] with y hy
      rw [le_inv_mul_iff₀ hm1]
      linarith
    have := harmonicMeasure_le hv' hx
    rw [le_inv_mul_iff₀ hm1] at this
    linarith
  have h1 := key p hp
  have h2 : 0 < m * (1 - harmonicMeasure D A p) := mul_pos hm0 (sub_pos.2 h)
  linarith

end PD
