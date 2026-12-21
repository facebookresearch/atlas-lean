# The ouroboros problem on ℤ² is undecidable

No algorithm decides whether a tileset graph for $\mathbb Z^2$ with its standard generators admits an ouroboros, a correctly tiled simple non-trivial cycle.

**Theorem.** Let $S=\{(1,0),(0,1)\}$ be the standard generating set of $\mathbb Z^2$. The ouroboros problem for $(\mathbb Z^2,S)$, in the sense of [domino snake problems](domino-snake-problems-on-groups.md), is undecidable: no algorithm decides, given a tileset graph $\Gamma$ for $(\mathbb Z^2,S)$, whether a $\Gamma$-ouroboros exists.

## Depends on

- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Wang tiles give tileset graphs with the same snakes](wang-tiles-give-tileset-graphs-with-the-same-snakes.md)
- [The Wang-tile ouroboros problem on ℤ² is undecidable](wang-tile-ouroboros-problem-is-undecidable.md)
- [The ouroboros problem is semi-decidable on groups with solvable word problem](ouroboros-problem-is-semi-decidable-with-solvable-word-problem.md)

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Theorem 1 in Section 3 (the ouroboros problem for $\mathbb Z^2$ with its standard generators is $\Sigma^0_1$-complete, citing the two papers below) and Proposition 2.
- H.-D. Ebbinghaus, "Undecidability of some domino connectability problems", *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 28 (1982), pp. 331–336, doi:[10.1002/malq.19820282204](https://doi.org/10.1002/malq.19820282204).
- Jarkko Kari, "Infinite snake tiling problems", in *Developments in Language Theory (DLT 2002)*, Lecture Notes in Computer Science 2450, Springer, 2003, pp. 67–77, doi:[10.1007/3-540-45005-X_6](https://doi.org/10.1007/3-540-45005-X_6).
