# M07 — The capacity of the random archipelago is a random variable
File `RandomCapacity.lean`. The paper does not speak of measurability. Notation `Q̂ = hatSet D φ Q`, `𝒰ₙ = capacityBasis d n`.
* `measurableSet_hatSet`: for `Q = ∅` it is empty. For compact `Q ≠ ∅`: `B̄(p,φ(p))∩Q ≠ ∅ ⟺ infDist p Q ≤ φ(p)` (the distance is attained), measurable.
* `measurable_capFunctional`: `Q \ 𝒰ₙ` is compact, `Eₙ = hatSet D φ (Q \ 𝒰ₙ)` measurable, `{ξ : ξ(Eₙ) = 0}` measurable (`Measure.measurable_coe`). The inner infimum is `cap 𝒰ₙ` on this set and `∞` off it. `Measurable.iInf` over `n`.
* `capFunctional_restrict_hatSet`: `Eₙ ⊆ Q̂`, so `(ξ|_{Q̂})(Eₙ) = ξ(Eₙ)` (`Measure.restrict_apply`, inter).
* `capFunctional_eq_capacity`. `A = archipelago D φ ξ`. `≥`: if `ξ(Eₙ) = 0`, no atom is in `Eₙ`; so a ball `B̄(p,φ(p))` of the archipelago does not meet `Q \ 𝒰ₙ`: `A∩Q ⊆ 𝒰ₙ` and `cap(A∩Q) ≤ cap 𝒰ₙ`. `≤`: `A∩Q` is the union over the atoms `p ∈ Q̂ ⊆ K` of `B̄(p,φ(p))∩Q`: finitely many (`finite_atoms`), so compact. For `t > cap(A∩Q)`
  there is `n` with `A∩Q ⊆ 𝒰ₙ`, `cap 𝒰ₙ < t`; no atom is in `Eₙ`, so `ξ(Eₙ) = 0` by `apply_eq_zero`; the functional is `< t`.
* `capacity_archipelago_inter_le`: with the finite set `J` of atoms in `Q̂`: `cap(A∩Q) ≤ ∑_{p∈J}cap B̄(p,φ(p)) = ∑_Jφ(p)^(d-2) ≤ ∑_Jφ(p)^(d-2)ξ{p} ≤ ∫_{Q̂}φ^(d-2)dξ`.

## Implementation notes
* The proof follows the document. Membership in the archipelago is the public lemma `mem_archipelago_iff`.
* Common to the ball and to Section 5: `IsPoissonProcess.aemeasurable_capacity_archipelago`, `isOpen_diff_archipelago_of_hatSet_subset`, for a general open set `D`.
