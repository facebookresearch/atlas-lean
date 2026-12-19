# The ouroboros problem on ℤ² is undecidable

No algorithm decides whether a tileset graph for $\mathbb Z^2$ with its standard generators admits an ouroboros, a correctly tiled simple non-trivial cycle.

**Theorem.** Let $S=\{(1,0),(0,1)\}$ be the standard generating set of $\mathbb Z^2$. The ouroboros problem for $(\mathbb Z^2,S)$, in the sense of [domino snake problems](domino-snake-problems-on-groups.md), is undecidable: no algorithm decides, given a tileset graph $\Gamma$ for $(\mathbb Z^2,S)$, whether a $\Gamma$-ouroboros exists.

## Depends on

- [Domino snake problems on finitely generated groups](domino-snake-problems-on-groups.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Expansion

Aubrun and Bitar recall the theorem in the stronger form that the problem is $\Sigma^0_1$-complete, citing Ebbinghaus (1982) and Kari (2002), and their Proposition 2 gives the easy half: since $\mathbb Z^2$ has a decidable word problem, trying all tilings of the simple closed paths described by words of increasing length semi-decides the problem. A good expansion follows the undecidability proofs of Ebbinghaus and Kari, which are posed for Wang tiles: it states their constructions as planned pages with the prerequisites they use, and links the translation between Wang tiles and tileset graphs (Lemmas 4 and 5 in Appendix B of Aubrun and Bitar).

## Sources

- Nathalie Aubrun and Nicolas Bitar, "Domino Snake Problems on Groups", in *Fundamentals of Computation Theory (FCT 2023)*, Lecture Notes in Computer Science 14292, Springer, 2023, pp. 46–59, doi:[10.1007/978-3-031-43587-4_4](https://doi.org/10.1007/978-3-031-43587-4_4); read in arXiv:2307.12655v1 ([arXiv](https://arxiv.org/abs/2307.12655v1)), whose numbering is used: Theorem 1 in Section 3 (the ouroboros problem for $\mathbb Z^2$ with its standard generators is $\Sigma^0_1$-complete, citing the two papers below) and Proposition 2.
- H.-D. Ebbinghaus, "Undecidability of some domino connectability problems", *Zeitschrift für mathematische Logik und Grundlagen der Mathematik* 28 (1982), pp. 331–336, doi:[10.1002/malq.19820282204](https://doi.org/10.1002/malq.19820282204).
- Jarkko Kari, "Infinite snake tiling problems", in *Developments in Language Theory (DLT 2002)*, Lecture Notes in Computer Science 2450, Springer, 2003, pp. 67–77, doi:[10.1007/3-540-45005-X_6](https://doi.org/10.1007/3-540-45005-X_6).
