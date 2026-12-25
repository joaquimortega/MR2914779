# Blueprint of the formalization of MR2914779

T. Carroll, J. O'Donovan, J. Ortega-Cerdà, *On Lundh's percolation diffusion*, Stochastic Process. Appl. 122 (2012), 1988–1997.
The printed paper is the authority. The Lean files are the source of the statements; the documents give the proofs, for an implementer who has only them.

| Document | Lean files | Content | In the paper |
|---|---|---|---|
| M01_Bridge | `Superharmonic`, `SuperharmonicTools`, `Bridge` | superharmonic functions, avoidable sets | p. 1990 |
| M02_Capacity | `Capacity` | potentials, capacity, (18) | p. 1994 |
| M03_Whitney | `Whitney` | cubes, bounded overlap, existence | p. 1991 |
| M04_Green | `Green`, `GreenApprox` | Green kernel; superharmonic functions as limits of potentials | — |
| M05_LemmaOne | `LemmaOneIf`, `LimitMeasure`, `BoundaryDensity`, `LemmaOne` | Lemma 1 | p. 1992 (quoted there) |
| M06_Poisson | `Poisson` | the Poisson process | p. 1989 |
| M07_RandomCapacity | `RandomCapacity` | measurability of the capacities | not discussed |
| M08_LemmaThree | `CubeEstimate`, `Admissible`, `PropositionOne` | Lemma 3, Proposition 1 | pp. 1992–1995 |
| M09_RandomSeries | `RandomSeries` | Lemmas 2 and 4 | pp. 1992, 1995 |
| M10_TheoremOne | `TheoremOne` | Theorem 1, Corollary 1, (11), (12) | pp. 1990–1991, 1995–1996 |
| M11_Space | `SpaceCubes`, `SpaceWiener`, `SpaceAdmissible`, `SpaceTheorem` | Section 5 | pp. 1996–1997 |

Imports: Defs → Superharmonic → SuperharmonicTools; Superharmonic → Bridge; Defs → Capacity, Whitney, Poisson; SuperharmonicTools + Capacity → Green → GreenApprox;
Bridge + Green + Whitney → LemmaOneIf; Green → LimitMeasure → BoundaryDensity; all of them → LemmaOne; Capacity + Poisson → RandomCapacity; RandomCapacity + Whitney → CubeEstimate → Admissible → PropositionOne, RandomSeries;
LemmaOne + PropositionOne + RandomSeries → TheoremOne; Whitney → SpaceCubes; LemmaOne + SpaceCubes → SpaceWiener; RandomCapacity + SpaceCubes → SpaceAdmissible; SpaceWiener + SpaceAdmissible + RandomSeries → SpaceTheorem.

Conventions: `d ≥ 3`; `C`, `c` are positive constants that depend on `d` only unless something else is said; `σ` is `volume.toSphere`, the surface measure (total mass `d σ_d`, `σ_d` the volume of the unit ball);
`U^μ = potential μ`; `c_d = newtonConst d`; `N0 = newtonianKernel d`; `p̂ = d - 2`.
