# Two-variable fluted logic with three transitive relations is undecidable

Without equality, three binary predicates interpreted as transitive relations already make satisfiability and finite satisfiability of two-variable fluted sentences undecidable.

**Theorem (Pratt-Hartmann and Tendera).** The problems $\mathrm{Sat}(\mathcal{FL}^2\,3\mathrm T)$ and $\mathrm{FinSat}(\mathcal{FL}^2\,3\mathrm T)$ are undecidable. That is, there is no algorithm that decides, for a sentence of the two-variable [fluted fragment](fluted-fragment.md) without equality, over a relational signature with ordinary predicates of arity at most $2$ and three distinguished binary predicates $T_0, T_1, T_2$, whether it has a model in which $T_0, T_1, T_2$ are transitive (Theorem 29), and none that decides whether it has such a finite model (Theorem 30). The first proof reduces from the infinite tiling problem with initial condition (Proposition 22 of the source); since the grid formula is an axiom of infinity, Proposition 23 does not apply, and the second proof reduces from the finite tiling problem with initial and final conditions (also Proposition 22).

Both results continue to hold for sentences in the intersection of the fluted fragment with the two-variable guarded fragment, and when the three distinguished relations are required to be equivalence relations (Corollary 31 of the source).

## Depends on


- [Fluted fragment](fluted-fragment.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Two-variable guarded fragment](two-variable-guarded-fragment.md)

## Proof depends on


- [Tiling a quadrant or rectangle](quadrant-or-rectangle-tiling.md)
- [Vertical tile compatibility along the fluted grid map](fluted-grid-vertical-tile-transfer.md)
- [Rightmost marks persist down a witness column](finite-grid-rightmost-mark-propagation.md)

## Expansion

*Satisfiability.* The reduction starts with a tiling system and a tile $C_0$ prescribed at the origin of $\mathbb N^2$. It needs the full sentence $\varphi_{\mathrm{grid}}$: the local-address partition, the control predicates and their address restrictions, the initial witness, and the clauses that force an infinite chain in boustrophedon order. The grid argument must show that the sentence is an axiom of infinity and that the three transitive relations supply the required horizontal and vertical neighbor links along the chain. The vertical tile-transfer lemma checks compatibility once the grid map and its vertical links are given; it does not construct the map or prove those links. The full tile sentence $\varphi_{\mathrm{tile}}$, the unique-tile and initial-tile checks, and the horizontal transfer still enter the extraction of a tiling from a model. The converse needs the intended grid model and its expansion by the tile labels of a given tiling.

*Finite satisfiability.* Since $\varphi_{\mathrm{grid}}$ is an axiom of infinity, Proposition 23 does not give the finite result by that sentence. The finite reduction starts with positive rectangles and prescribed initial and final tiles. It needs the full modified sentence $\varphi_{\mathrm{sgrid}}$, including the rightmost-column restriction, propagation, the revised initial witness, and the bottom-row stopping rule. The propagation lemma explains why a marked downward witness passes its mark to subsequent witnesses in the same column, but does not show that the chain can stop. The stopping argument must reconcile the printed index ranges: (66) permits the rightmost mark at even first address indices, whereas (69) introduces the stopping exception in clauses for odd first address indices. The proof must extract an even square $\{0,\ldots,2n-1\}^2$ with $n\ge1$ from a finite model. In the conjunction of $\varphi_{\mathrm{sgrid}}$ and $\varphi_{\mathrm{tile}}$, equation (70) requires elements marked both diagonal and rightmost to carry the prescribed final tile $C_1$, using the same unary tile predicate as the tile sentence. The proof must show that these two marks identify the final corner of the extracted square and that a tiling of an even square yields a finite model of the full conjunction. The passage from arbitrary positive rectangles with the two prescribed corner tiles to even squares also needs justification.

*Tiling undecidability.* The two premises are undecidability of quadrant tiling with a prescribed initial tile and of tiling some positive rectangle with prescribed initial and final tiles. Proposition 22 states both results; their proofs remain separate prerequisites.

## Sources

- I. Pratt-Hartmann and L. Tendera, "The fluted fragment with transitive relations", *Annals of Pure and Applied Logic* 173(1), 2022, article 103042, <https://doi.org/10.1016/j.apal.2021.103042>; numbers from arXiv:2006.11169v1, <https://arxiv.org/abs/2006.11169v1>: Section 4.2: Theorem 29, Theorem 30 and Corollary 31; Proposition 22.
