# Satisfiability of quantified announcement logics with common knowledge

Adding common knowledge to arbitrary, group and coalition announcement logic gives the logics APALC, GALC and CALC of the page on [quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md). Over models in which every agent's relation is an equivalence relation, their satisfiability problems are $\Sigma^1_1$-hard, since the recurring tiling problem reduces to them, and their sets of valid formulas are neither recursively enumerable nor co-recursively enumerable. Without common knowledge, satisfiability of APAL, GAL and CAL with at least two agents is undecidable, by reductions from a tiling problem ([multi-agent quantified announcement satisfiability is undecidable](../../multi-agent-quantified-satisfiability.md)).

- [Satisfiability of APALC, GALC and CALC with three agents is Σ¹₁-hard](qpalc-satisfiability-is-sigma-1-1-hard.md)
- [With three agents, the valid formulas of APALC, GALC and CALC are neither recursively enumerable nor co-recursively enumerable](qpalc-validities-are-neither-re-nor-co-re.md)
- [Σ¹₁ properly contains the co-recognizable problems](co-re-is-a-proper-subclass-of-sigma-1-1.md)
- [Some problem in Σ¹₁ is not recognizable by a multi-stack machine](sigma-1-1-has-a-non-recognizable-problem.md)
- [The grid formula of a set of tiles with a designated tile](grid-formula.md)
- [Grid points and their coordinate labels](labels-of-grid-points.md)
- [PALC indistinguishability of grid points](palc-indistinguishability-of-grid-points.md)
- [North paths of equal length from one grid point have PALC-indistinguishable endpoints](north-paths-from-one-grid-point.md)
- [A tiling of the quadrant in which the designated tile stays in the first column gives a model of the grid formula](tiling-gives-model-of-grid-formula.md)
- [A model of the grid formula gives a tiling of the quadrant](model-of-grid-formula-gives-tiling.md)
- [A tiling with the designated tile infinitely often and only in the first column exists exactly when an APALC formula is satisfiable](first-column-recurrence-and-row-announcement.md)

The construction uses three agents: $s$ cannot distinguish the five states of one tile, $v$ links the north part of a tile with the south part of the tile above, and $h$ links the east part of a tile with the west part of the tile to its right. The grid formula $\Psi_T$ uses common knowledge of all three agents to force these local conditions everywhere, and the arbitrary announcement quantifier to make the tiles above and to the right of a tile unique up to indistinguishability by formulas of public announcement logic with common knowledge. Announcing $\blacksquare_{\{h,s\}}\neg p^*$ then removes every row whose first tile is the designated tile, and the formula $\Psi_T \wedge \blacksquare_{\{v,s\}}[\blacksquare_{\{h,s\}}\neg p^*]\neg\Psi_T$ says that no tiled quadrant survives that announcement. The source notes that its results do not generalise in any obvious way to models with arbitrary agent relations.

## Sources

R. Galimullin and L. B. Kuijer, "Satisfiability of arbitrary public announcement logic with common knowledge is Σ¹₁-hard", in *Proceedings of the Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2023)*, Electronic Proceedings in Theoretical Computer Science 379, 2023, pp. 260–271, doi:[10.4204/EPTCS.379.21](https://doi.org/10.4204/EPTCS.379.21); read as [arXiv:2307.05060v1](https://arxiv.org/abs/2307.05060v1), the published typeset version with the proceedings' page numbers: Section 1, pp. 260–262; Section 2, pp. 262–263; Section 3, pp. 263–269; Section 4, p. 270.
