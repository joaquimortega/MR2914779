/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PercolationDiffusion.Superharmonic

/-!
# Avoidable sets and superharmonic functions on the whole ball

A relatively closed subset `A` of the unit ball is avoidable if and only if there is a continuous
superharmonic function on the *whole* ball with values in `[0, 1]`, equal to `1` on `A` and less
than `1` somewhere. One direction truncates an upper function of the Perron family by `1` and
extends it by `1` on `A`; the other restricts the function to `𝔹 \ A`, where it is an upper
function. This is the form of avoidability used in Carroll, O'Donovan and Ortega-Cerdà, *On Lundh's
percolation diffusion* (p. 1990). Blueprint: `blueprint/M01_Bridge.md`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace PD

variable {d : ℕ} {A : Set (Space d)} {v : Space d → ℝ}

/-- If the harmonic measure of `A` in the open set `D` is less than `1` somewhere, there is a
superharmonic function on the whole of `D`, with values in `[0, 1]`, equal to `1` on `A` and less
than `1` somewhere. -/
theorem exists_superharmonicOn_of_harmonicMeasure_lt {D : Set (Space d)} {x₀ : Space d}
    (hD : IsOpen D) (hcl : IsOpen (D \ A)) (hx₀ : x₀ ∈ D \ A) (hlt : harmonicMeasure D A x₀ < 1) :
    ∃ v : Space d → ℝ, SuperharmonicOn v D ∧ (∀ x ∈ D, 0 ≤ v x) ∧ (∀ x, v x ≤ 1) ∧
      (∀ x ∈ A, v x = 1) ∧ ∃ x ∈ D, v x < 1 := by
  classical
  obtain ⟨u, hu, hux⟩ := exists_isSupersolution_lt hx₀ hlt
  have hw := hu.min_one hcl
  set w : Space d → ℝ := fun x ↦ min (u x) 1
  set v : Space d → ℝ := fun x ↦ if x ∈ A then 1 else w x
  have hvA : ∀ x ∈ A, v x = 1 := fun x hx ↦ ite_eq_left hx
  have hvn : EqOn v w (D \ A) := fun x hx ↦ ite_eq_right hx.2
  have hv1 : ∀ x, v x ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ A
    · exact (hvA x hx).le
    · simp only [v, ite_eq_right hx]; exact min_le_right _ _
  have hsw : SuperharmonicOn v (D \ A) := hw.superharmonicOn.congr hcl hvn
  have hc : ContinuousOn v D := by
    intro ξ hξ
    by_cases hA : ξ ∈ A
    · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · rw [hvA ξ hA] at ha
        have := eventually_nhdsWithin_iff.1 (hw.boundary ξ hA ((1 - a) / 2) (by linarith))
        filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with z hz hzb
        by_cases hzA : z ∈ A
        · rwa [hvA z hzA]
        · rw [hvn ⟨hzb, hzA⟩]; linarith [hz ⟨hzb, hzA⟩]
      · rw [hvA ξ hA] at ha
        exact Eventually.of_forall fun z ↦ (hv1 z).trans_lt ha
    · exact (hsw.continuousOn.continuousAt (hcl.mem_nhds ⟨hξ, hA⟩)).continuousWithinAt
  refine ⟨v, ⟨hc, fun ξ hξ ↦ ?_⟩, fun ξ hξ ↦ ?_, hv1, hvA, x₀, hx₀.1, ?_⟩
  · by_cases hA : ξ ∈ A
    · obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hξ)
      filter_upwards [Ioo_mem_nhdsGT hε] with s hs
      rw [hvA ξ hA]
      have hi : IntegrableOn v (ball ξ s) :=
        ((hc.mono hεU).integrableOn_compact (isCompact_closedBall ξ ε)).mono_set
          (ball_subset_closedBall.trans (closedBall_subset_closedBall hs.2.le))
      have hpos := (measure_ball_pos volume ξ hs.1).ne'
      calc ⨍ y in ball ξ s, v y ≤ ⨍ _ in ball ξ s, (1 : ℝ) := by
            rw [setAverage_eq, setAverage_eq]
            exact smul_le_smul_of_nonneg_left (setIntegral_mono_on hi
              (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun z _ ↦ hv1 z)
              (inv_nonneg.2 measureReal_nonneg)
        _ = 1 := setAverage_const hpos measure_ball_lt_top.ne 1
    · exact hsw.setAverage_le ξ ⟨hξ, hA⟩
  · by_cases hA : ξ ∈ A
    · rw [hvA ξ hA]; exact zero_le_one
    · rw [hvn ⟨hξ, hA⟩]; exact hw.nonneg ξ ⟨hξ, hA⟩
  · rw [hvn hx₀]; exact min_lt_of_left_lt hux

/-- A nonnegative superharmonic function on the open set `D`, at least `1` on `A`, is at least the
harmonic measure of `A`; so this is less than `1` where the function is. -/
theorem SuperharmonicOn.harmonicMeasure_lt_one {D : Set (Space d)} {x : Space d} (hD : IsOpen D)
    (hA : A ⊆ D) (hv : SuperharmonicOn v D) (h0 : ∀ x ∈ D, 0 ≤ v x) (h1 : ∀ x ∈ A, 1 ≤ v x)
    (hx : x ∈ D) (hlt : v x < 1) : x ∉ A ∧ harmonicMeasure D A x < 1 := by
  have hxA : x ∉ A := fun h ↦ (h1 x h).not_gt hlt
  have hs : IsSupersolution D A v := by
    refine ⟨⟨hv.continuousOn.mono sdiff_subset, fun x hx ↦ hv.setAverage_le x hx.1⟩,
      fun x hx ↦ h0 x hx.1, fun ξ hξ δ hδ ↦ ?_⟩
    have hc : ContinuousAt v ξ := hv.continuousOn.continuousAt (hD.mem_nhds (hA hξ))
    exact nhdsWithin_le_nhds (hc.eventually (eventually_ge_nhds (by linarith [h1 ξ hξ])))
  exact ⟨hxA, (harmonicMeasure_le hs ⟨hx, hxA⟩).trans_lt hlt⟩

/-- An avoidable set carries a superharmonic function on the whole ball which is `1` on the set and
smaller than `1` somewhere. -/
theorem Avoidable.exists_superharmonicOn (hcl : IsOpen (ball 0 1 \ A)) (h : Avoidable A) :
    ∃ v : Space d → ℝ, SuperharmonicOn v (ball 0 1) ∧ (∀ x ∈ ball (0 : Space d) 1, 0 ≤ v x) ∧
      (∀ x ∈ ball (0 : Space d) 1, v x ≤ 1) ∧ (∀ x ∈ A, v x = 1) ∧
      ∃ x ∈ ball (0 : Space d) 1, v x < 1 := by
  obtain ⟨x₀, hx₀, hlt⟩ := h
  obtain ⟨v, hv, h0, h1, hvA, hx⟩ :=
    exists_superharmonicOn_of_harmonicMeasure_lt isOpen_ball hcl hx₀ hlt
  exact ⟨v, hv, h0, fun x _ ↦ h1 x, hvA, hx⟩

/-- A nonnegative superharmonic function on the ball, at least `1` on `A` and less than `1`
somewhere, shows that `A` is avoidable. -/
theorem SuperharmonicOn.avoidable (hA : A ⊆ ball 0 1) (hv : SuperharmonicOn v (ball 0 1))
    (h0 : ∀ x ∈ ball (0 : Space d) 1, 0 ≤ v x) (h1 : ∀ x ∈ A, 1 ≤ v x)
    (hlt : ∃ x ∈ ball (0 : Space d) 1, v x < 1) : Avoidable A := by
  obtain ⟨x, hx, hvx⟩ := hlt
  obtain ⟨hxA, h⟩ := hv.harmonicMeasure_lt_one isOpen_ball hA h0 h1 hx hvx
  exact ⟨x, ⟨hx, hxA⟩, h⟩

end PD
