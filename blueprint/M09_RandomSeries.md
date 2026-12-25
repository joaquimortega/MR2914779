# M09 — The random series: Lemmas 2 and 4
File `RandomSeries.lean`. Paper pp. 1992 and 1995. Lemma 2 of the paper speaks of minimal thinness; here it is stated with the series (13), which by [1] is the same thing.
* `exists_colouring`: define `g` by strong recursion on `k` (`Nat.strongRec`, or by induction a colouring of `{0..k}` extending the last one): among the `n+1` colours one is not used by the `j < k` with `r j k` (at most `n` of them). For `j < k` related, `g k ≠ g j`; for `k < j` use the symmetry.
* `measure_tsum_ne_top_eq_zero_or_one`. `ι` finite: the sum is finite everywhere, probability `1` (`P` is a probability measure: from `hind`? if `ι` is empty, `iIndepFun` still says `P univ = 1`; look for `iIndepFun.isProbabilityMeasure`). `ι` infinite: transport to `ℕ` by a bijection (`iIndepFun.precomp`). The event `{∑X < ∞}` is, for every `n`, equal to `{∑_{k≥n}X_k < ∞}` (finite terms), so it is in the tail σ-algebra:
  Kolmogorov `measure_zero_or_one_of_measurableSet_limsup_atTop` with the σ-algebras `comap (X k)`.
* `tsum_lintegral_ne_top_of_ae`: `Yₖ = (Xₖ).toReal`, independent, `0 ≤ Yₖ ≤ B`. Tau Ceti `ae_exists_tendsto_partialSum_iff_threeSeries`: a.s. convergence gives the convergence of `∑𝔼[Yₖ1_{|Yₖ|≤c}]` for the truncation `c = B + 1`, i.e. `∑𝔼Yₖ < ∞`. (If the level is fixed to `1`, scale by `1/(B+1)`.) Finite `ι`: trivial.
* `exists_term_le`: `ρₖ ≥ √dℓₖ`; `cap(A∩Qₖ) ≤ cap Qₖ ≤ (√dℓₖ)^(d-2)` (`Qₖ ⊆ closedBall aₖ (√dℓₖ)`): the term is `≤ ℓₖ²(√dℓₖ)^(-2) = 1/d`.
* `exists_independent_groups`: relation `r j k := (Q̂ⱼ ∩ Q̂ₖ).Nonempty`, symmetric (`j = k` is allowed, and counted in `hn`); colouring `g`. `Yₖ(ω) = min(capFunctional D φ Qₖ (N ω), cap Qₖ)`: measurable; a.s. (`ae_isRegularIn`) equal to `cap(A∩Qₖ)`, for all `k` at once. For fixed `i` the sets `Q̂ₖ`, `g k = i`, are disjoint and measurable: `iIndepFun_restrict`, and `Yₖ = Fₖ((N ω)|_{Q̂ₖ})` with `Fₖ` measurable (`capFunctional_restrict_hatSet`): `iIndepFun.comp`.
* `tsum_mul_capacity_zero_one`: `Xₖ = wₖYₖ ≤ B`. `S = ∑ₖXₖ = ∑ᵢS_i` over the finitely many groups (`tsum_fiberwise` or `tsum_sigma'`; the versions with the prefix `ENNReal` are deprecated). `S < ∞ ⟺` all `Sᵢ < ∞`. Each has probability `0` or `1`: if one has `0`, `P(S<∞) = 0`; otherwise `1`. The event of the statement is a.s. equal to `{S < ∞}`. Second part: `⇒` a function with finite integral is a.e. finite (`ae_lt_top'`); `⇐` `S < ∞` a.s. implies `Sᵢ < ∞` a.s., so `∑_{g k = i}𝔼Xₖ < ∞`; add.
* `lemma2`, `lemma4`: `D = 𝔹`, `Q k = cube (a k) (ℓ k)`, `w k = ofReal(ℓₖ²/ρₖ^d)`; `exists_hatSet_subset`, `exists_encard_hatSet_le`, `intensity_lt_top`, `exists_term_le` with `A = univ`.

## Implementation notes
* The zero-one law uses Mathlib's form of Kolmogorov's law for an arbitrary index type and the cofinite filter
  (`measure_zero_or_one_of_measurableSet_limsup`), so no enumeration of the index type and no separate finite case are needed.
  Only `tsum_lintegral_ne_top_of_ae` transports to `ℕ`.
* `tsum_mul_capacity_zero_one` is the private `tsum_zero_one_of_independent_groups` (a statement about bounded random variables
  that are independent within each of finitely many groups) applied to `wₖYₖ`.
* In `exists_independent_groups` the variable `Yₖ` is the minimum of `capFunctional` and of `cap Qₖ`, so that the bound
  `Yₖ ≤ cap Qₖ` holds for every realisation.
* `exists_term_le` gives the bound `1` (the computation gives `1 / d`).
* `exists_colouring` is not proved by recursion: it is the theorem `SimpleGraph.colorable_succ_of_forall_exists_card_le` of Tau Ceti, applied to `SimpleGraph.fromRel`.
