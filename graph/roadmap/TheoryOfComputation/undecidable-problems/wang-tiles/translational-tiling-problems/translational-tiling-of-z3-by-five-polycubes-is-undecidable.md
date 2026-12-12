# Translational tiling of ℤ³ by five polycubes is undecidable

No algorithm decides whether a given set of exactly five polycubes tiles all of $\mathbb Z^3$ by translations.

**Theorem.** Fix the dimension $n=3$ and the number of tiles $k=5$. The following decision problem is undecidable: the input is a set $P$ of exactly five [polycubes](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md), each given as a nonempty finite face-connected subset of $\mathbb Z^3$, and the question is whether all of $\mathbb Z^3$ has an exact [translational tiling](translational-tilings-by-finitely-many-tiles.md) by members of $P$.

The five shapes are part of the input; the theorem does not say that one fixed set of five polycubes has an undecidable tiling problem. Only integer translations are allowed, with no rotations or reflections, and a tiling covers every cell of $\mathbb Z^3$ exactly once. The source formulates its decision problem for lattice tiles and integer translates in $\mathbb Z^n$; it does not establish the corresponding result for arbitrary real translations of geometric polycubes in $\mathbb R^3$, so this page does not repeat the retired node's claimed equivalence of those two problems. The source achieves the bound five and improves its earlier bound six; it does not claim that five is the least possible number.

In the reduction, a Wang tile set with fewer than three tiles is padded to three by adding tiles whose four edge colors are globally fresh and pairwise distinct; no added tile can match a neighbor along any edge, so it cannot occur in a valid tiling, and the padding preserves tileability.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Polycube](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Five-polycube Wang simulator tiling equivalence](five-polycube-wang-tile-tiling-equivalence.md)
- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)

## Sources

- Chao Yang and Zhujun Zhang, "Undecidability of translational tiling of the 4-dimensional space with a set of 4 polyhypercubes", *Science China Mathematics* 68(9), 2025, pp. 2173--2188, doi:[10.1007/s11425-024-2365-2](https://doi.org/10.1007/s11425-024-2365-2); numbering of arXiv:2409.00846v2 ([arXiv](https://arxiv.org/abs/2409.00846v2)): Problem 1 on p. 1 (fixed $k,n$, input tile set, and tiling all of $\mathbb Z^n$), Theorem 4 on p. 2 (five polycubes), and Section 2.3 on pp. 9--11 (reduction from Wang's domino problem through the five-polycube tiling equivalence).
