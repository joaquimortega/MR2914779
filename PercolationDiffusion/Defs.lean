/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

T. Carroll, J. O'Donovan, J. Ortega-Cerdà, *On Lundh's percolation diffusion*,
Stochastic Process. Appl. **122** (2012), 1988–1997 (MR2914779).

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems.

## Conventions

* The space is `Space d = ℝᵈ`, with `3 ≤ d` in the main theorems. The unit ball `𝔹` is `ball 0 1`,
  and the surface measure of the unit sphere is Mathlib's `volume.toSphere`, on `sphere 0 1`.
* `harmonicMeasure D A x` is the harmonic measure `ω(x, A, D \ A)` of the paper, by the method of
  Perron, Wiener and Brelot. The paper defines avoidability by it (p. 1990). These definitions are
  the ones of the formalization of MR2297888.
* A realisation of a point process is a measure on `ℝᵈ`, a sum of unit masses; its points are the
  atoms. `IsPoissonProcess` is the definition of `TauCeti.Probability.IsPoissonRandomMeasure`.
* Capacities, balayages and expectations take values in `[0, ∞]`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PD

/-- The Euclidean space `ℝᵈ`. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-! ## Harmonic measure and avoidable sets -/

/-- `v` is a (continuous) superharmonic function on `U`: it is continuous on `U`, and its value at
each point of `U` is at least its average on every small ball centred there. -/
structure SuperharmonicOn (v : Space d → ℝ) (U : Set (Space d)) : Prop where
  /-- `v` is continuous on `U`. -/
  continuousOn : ContinuousOn v U
  /-- The local super-mean-value property. -/
  setAverage_le : ∀ x ∈ U, ∀ᶠ s in 𝓝[>] (0 : ℝ), ⨍ y in ball x s, v y ≤ v x

/-- `v` is an upper function for the harmonic measure of `A` in `D`: it is superharmonic and
nonnegative on `D \ A`, and its lower limits at the points of `A` are at least `1`. -/
structure IsSupersolution (D A : Set (Space d)) (v : Space d → ℝ) : Prop where
  /-- `v` is superharmonic on `D \ A`. -/
  superharmonicOn : SuperharmonicOn v (D \ A)
  /-- `v` is nonnegative on `D \ A`. -/
  nonneg : ∀ x ∈ D \ A, 0 ≤ v x
  /-- The lower limits of `v` on `A` are at least `1`. -/
  boundary : ∀ ξ ∈ A, ∀ δ > 0, ∀ᶠ x in 𝓝[D \ A] ξ, 1 - δ ≤ v x

open Classical in
/-- The harmonic measure `ω(x, A, D \ A)` of the obstacles `A` in the domain `D`, at `x ∈ D \ A`:
the infimum of the upper functions. It is `1` for `x ∈ A`, and it has no meaning for
`x ∉ D ∪ A`. -/
def harmonicMeasure (D A : Set (Space d)) (x : Space d) : ℝ :=
  if x ∈ A then 1 else sInf {t : ℝ | ∃ v, IsSupersolution D A v ∧ v x = t}

/-- The set of obstacles `A` in the unit ball is avoidable: its harmonic measure is less than `1`
at some point of the ball outside `A` (p. 1990). -/
def Avoidable (A : Set (Space d)) : Prop :=
  ∃ x ∈ ball (0 : Space d) 1 \ A, harmonicMeasure (ball 0 1) A x < 1

/-! ## The Poisson point process and the archipelago of obstacles -/

/-- The random measure `N` is a Poisson point process with mean measure `Λ`: the numbers of points
in disjoint sets are independent, and the number of points in `A` has the Poisson law of mean
`Λ A` (it is almost surely infinite if `Λ A = ∞`). -/
def IsPoissonProcess {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω)
    (N : Ω → Measure X) (Λ : Measure X) : Prop :=
  Measurable N ∧
    (∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i) ∧ Λ (A i) < ∞) →
      Pairwise (Function.onFun Disjoint A) →
        iIndepFun (fun i ω ↦ N ω (A i)) P ∧
          ∀ i, HasLaw (fun ω ↦ N ω (A i))
            ((poissonMeasure (Λ (A i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P)
    ∧ ∀ A, MeasurableSet A → Λ A = ∞ → ∀ᵐ ω ∂P, N ω A = ∞

/-- The mean measure `dμ = ν(x) dx` on the domain `D`; it is the unit ball except in Section 5. -/
def intensity (D : Set (Space d)) (ν : Space d → ℝ) : Measure (Space d) :=
  (volume.restrict D).withDensity fun x ↦ ENNReal.ofReal (ν x)

/-- The archipelago `A_𝒫` of (8): the union of the closed balls `B̄(p, φ(p))`, for the points `p`
of the realisation `ξ` in the domain `D`; it is the unit ball except in Section 5. -/
def archipelago (D : Set (Space d)) (φ : Space d → ℝ) (ξ : Measure (Space d)) : Set (Space d) :=
  ⋃ p ∈ {p ∈ D | ξ {p} ≠ 0}, closedBall p (φ p)

/-- The assumptions on the radius function `φ` and on the intensity `ν`. Measurability and the
signs are implicit in the paper; the other fields are (5), (6) and (7). -/
structure Admissible (φ ν : Space d → ℝ) : Prop where
  /-- `φ` is measurable. -/
  measurable_radius : Measurable φ
  /-- `ν` is measurable. -/
  measurable_intensity : Measurable ν
  /-- The radii are positive. -/
  radius_pos : ∀ x ∈ ball (0 : Space d) 1, 0 < φ x
  /-- The intensity is nonnegative. -/
  intensity_nonneg : ∀ x ∈ ball (0 : Space d) 1, 0 ≤ ν x
  /-- Condition (5): `φ` and `ν` have comparable values at `x` and in `B(x, (1 - |x|) / 2)`. -/
  comparable : ∃ C > (1 : ℝ), ∀ x ∈ ball (0 : Space d) 1, ∀ y ∈ ball x ((1 - ‖x‖) / 2),
    (1 / C * φ x ≤ φ y ∧ φ y ≤ C * φ x) ∧ 1 / C * ν x ≤ ν y ∧ ν y ≤ C * ν x
  /-- Condition (6): `φ(x) / (1 - |x|) ≤ c < 1`. -/
  radius_le : ∃ c < (1 : ℝ), ∀ x ∈ ball (0 : Space d) 1, φ x / (1 - ‖x‖) ≤ c
  /-- Condition (7): `(1 - |x|) φ(x)^(d-2) ν(x) = O(1 / (1 - |x|))` as `|x| → 1⁻`. -/
  isBigO : (fun x : Space d ↦ (1 - ‖x‖) * φ x ^ (d - 2) * ν x) =O[comap norm (𝓝[<] 1)]
    fun x ↦ 1 / (1 - ‖x‖)

/-- The Poisson balayage (9), at the point `τ` of the unit sphere, of the measure
`(1 - |x|²) φ(x)^(d-2) ν(x) dx`. -/
def balayage (φ ν : Space d → ℝ) (τ : sphere (0 : Space d) 1) : ℝ≥0∞ :=
  ∫⁻ x in ball (0 : Space d) 1,
    ENNReal.ofReal ((1 - ‖x‖ ^ 2) ^ 2 / ‖x - τ‖ ^ d * φ x ^ (d - 2) * ν x)

/-- Percolation diffusion: with positive probability the archipelago of obstacles is avoidable.
(`P` is applied as an outer measure; by Theorem 1 the event has probability `0` or `1`.) -/
def PercolationDiffusion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Measure (Space d)) (φ : Space d → ℝ) : Prop :=
  P {ω | Avoidable (archipelago (ball 0 1) φ (N ω))} ≠ 0

/-! ## Newtonian capacity, Whitney cubes and the Wiener-type series -/

/-- The Newtonian potential `∫ |x - y|^(2-d) dμ(y)`, with values in `[0, ∞]`; the kernel is `∞` at
`y = x` when `3 ≤ d`. -/
def potential (μ : Measure (Space d)) (x : Space d) : ℝ≥0∞ :=
  ∫⁻ y, (edist x y ^ (d - 2))⁻¹ ∂μ

/-- The Newtonian capacity of `E`, by the dual formula: the infimum of the masses of the measures
whose potential is at least `1` on `E`. It is normalised so that a ball of radius `r` has capacity
`r^(d-2)` (`PD.capacity_closedBall`). -/
def capacity (E : Set (Space d)) : ℝ≥0∞ :=
  ⨅ (μ : Measure (Space d)) (_ : ∀ x ∈ E, 1 ≤ potential μ x), μ univ

/-- The closed cube with sides parallel to the axes, lowest corner `a` and side length `ℓ`. -/
def cube (a : Space d) (ℓ : ℝ) : Set (Space d) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + ℓ}

/-- The cubes `Q k = cube (a k) (ℓ k)` are a Whitney decomposition of the unit ball: they have
disjoint interiors, they cover the ball, and `diam Q ≤ dist(Q, 𝕊) ≤ 4 diam Q` (p. 1991). The
diameter of `Q` is `√d ℓ`, and its distance to the sphere is the minimum of `1 - |x|` on `Q`. -/
structure IsWhitney (a : ℕ → Space d) (ℓ : ℕ → ℝ) : Prop where
  /-- The sides are positive. -/
  pos : ∀ k, 0 < ℓ k
  /-- The interiors of the cubes are disjoint. -/
  disjoint : ∀ j k, j ≠ k → Disjoint (interior (cube (a j) (ℓ j))) (interior (cube (a k) (ℓ k)))
  /-- The union of the cubes is the open unit ball. -/
  iUnion_eq : ⋃ k, cube (a k) (ℓ k) = ball 0 1
  /-- `diam Q ≤ dist(Q, 𝕊)`. -/
  diam_le : ∀ k, ∀ x ∈ cube (a k) (ℓ k), √d * ℓ k ≤ 1 - ‖x‖
  /-- `dist(Q, 𝕊) ≤ 4 diam Q`. -/
  le_diam : ∀ k, ∃ x ∈ cube (a k) (ℓ k), 1 - ‖x‖ ≤ 4 * (√d * ℓ k)

/-- The Wiener-type series (13), `W(A, τ) = ∑ ℓ(Qₖ)² ρₖ(τ)^(-d) cap (A ∩ Qₖ)`, where `ρₖ(τ)` is
the distance from `Qₖ` to the point `τ` of the unit sphere. -/
def wienerSeries (a : ℕ → Space d) (ℓ : ℕ → ℝ) (A : Set (Space d)) (τ : sphere (0 : Space d) 1) :
    ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (ℓ k ^ 2 / infDist (τ : Space d) (cube (a k) (ℓ k)) ^ d) *
    capacity (A ∩ cube (a k) (ℓ k))

/-! ## Percolation diffusion in space (Section 5) -/

/-- The set of obstacles `A` in `ℝᵈ` is avoidable: its harmonic measure is less than `1` at some
point outside `A`. -/
def AvoidableInSpace (A : Set (Space d)) : Prop :=
  ∃ x ∉ A, harmonicMeasure univ A x < 1

/-- The assumptions of Section 5 on the radius function and on the intensity in `ℝᵈ`. The paper
asks that `φ` and `ν` are roughly constant on the cubes `Qₖ` and that `|x|² φ(x)^(d-2) ν(x) = O(1)`.
Here `comparable` is (5) with `1 + |x|` in place of `1 - |x|`; it controls also the central cube,
which the paper leaves out. `radius_le` is the analogue of (6) at infinity; it is not in the paper,
but the criterion is false without it (see `NOTEBOOK.md`). -/
structure AdmissibleInSpace (φ ν : Space d → ℝ) : Prop where
  /-- `φ` is measurable. -/
  measurable_radius : Measurable φ
  /-- `ν` is measurable. -/
  measurable_intensity : Measurable ν
  /-- The radii are positive. -/
  radius_pos : ∀ x, 0 < φ x
  /-- The intensity is nonnegative. -/
  intensity_nonneg : ∀ x, 0 ≤ ν x
  /-- `φ` and `ν` have comparable values at `x` and in `B(x, (1 + |x|) / 2)`. -/
  comparable : ∃ C > (1 : ℝ), ∀ x, ∀ y ∈ ball x ((1 + ‖x‖) / 2),
    (1 / C * φ x ≤ φ y ∧ φ y ≤ C * φ x) ∧ 1 / C * ν x ≤ ν y ∧ ν y ≤ C * ν x
  /-- Far from the origin the obstacles are small in comparison with their distance to it. -/
  radius_le : ∃ c < (1 : ℝ), ∃ b : ℝ, ∀ x, φ x ≤ c * ‖x‖ + b
  /-- `|x|² φ(x)^(d-2) ν(x) = O(1)` as `|x| → ∞`. -/
  isBigO : (fun x : Space d ↦ ‖x‖ ^ 2 * φ x ^ (d - 2) * ν x) =O[Bornology.cobounded (Space d)]
    fun _ ↦ (1 : ℝ)

/-- The lowest corner of the cubes of Section 5. The cube with centre `0` and side `3^(j+1)` is
divided into `3^d` cubes of side `3^j`; the cube with index `(j, m)` has centre `3^j (m - 1)`, where
`1 = (1, …, 1)`. The central cube, `m = 1`, is left out. -/
def spaceCorner (q : ℕ × {m : Fin d → Fin 3 // m ≠ 1}) : Space d :=
  WithLp.toLp 2 fun i ↦ (3 : ℝ) ^ q.1 * (((q.2.val i : ℕ) : ℝ) - 3 / 2)

/-- The Wiener series (21) at infinity, `W(A, ∞) = ∑ ℓ(Qₖ)^(2-d) cap (A ∩ Qₖ)`. -/
def wienerSeriesAtInfinity (A : Set (Space d)) : ℝ≥0∞ :=
  ∑' q : ℕ × {m : Fin d → Fin 3 // m ≠ 1},
    ENNReal.ofReal ((((3 : ℝ) ^ q.1) ^ (d - 2))⁻¹) *
      capacity (A ∩ cube (spaceCorner q) (3 ^ q.1))

end PD
