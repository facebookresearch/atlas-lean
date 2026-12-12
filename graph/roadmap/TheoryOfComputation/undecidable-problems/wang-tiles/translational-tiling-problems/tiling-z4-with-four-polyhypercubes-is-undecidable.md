# Tiling ℤ⁴ by translations of four polyhypercubes is undecidable

Fix the dimension $n=4$ and the number of tiles $k=4$. The input is a four-element set $P=\{P_1,P_2,P_3,P_4\}$ of polyhypercubes, each a nonempty finite face-connected subset of $\mathbb{Z}^4$. No algorithm decides whether there are translation sets $A_1,A_2,A_3,A_4\subseteq\mathbb{Z}^4$ for which

$$
\mathbb{Z}^4=\bigsqcup_{i=1}^4\ \bigsqcup_{a\in A_i}(a+P_i).
$$

Thus the copies must cover all of four-dimensional lattice space exactly, without overlaps. Only integer translations are allowed, not rotations or reflections. Identifying each lattice cell with its closed unit hypercube gives a cover of $\mathbb{R}^4$ by these lattice translates whose interiors are pairwise disjoint. The four shapes vary with the input; the theorem does not assert that one fixed four-tile set has an undecidable tiling question.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Polycube](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Correctness of the four-polyhypercube Wang simulation](four-polyhypercube-wang-simulation-is-correct.md)
- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)

## Remarks

The source's claims beyond the statement above. Its introduction recalls that translational tiling is decidable in dimension one for every fixed number of tiles and for a single tile in dimension two, and its Section 4 presents $k\leq3$ as the next case rather than claiming that four is sharp. A later result proves that [tiling $\mathbb{Z}^4$ by three polyhypercubes is already undecidable](translational-tiling-of-four-dimensional-space-w.md).

The retired node's wording treated tiling $\mathbb{R}^4$ and tiling $\mathbb{Z}^4$ as equivalent without restricting the translation vectors. Problem 1 of the cited source defines the discrete problem for finite subsets of $\mathbb{Z}^n$ and integer translations, so this page makes that lattice restriction explicit rather than inheriting the broader claim.

## Sources

- Chao Yang and Zhujun Zhang, "Undecidability of translational tiling of the 4-dimensional space with a set of 4 polyhypercubes", *Science China Mathematics* 68(9), 2025, pp. 2173–2188, doi:[10.1007/s11425-024-2365-2](https://doi.org/10.1007/s11425-024-2365-2); numbering of arXiv:2409.00846v2 ([arXiv](https://arxiv.org/abs/2409.00846v2)): Problem 1 on p. 1 (fixed $k,n$ and the input problem), Theorem 3 on p. 2, the reduction and equivalence in Section 3.4 on pp. 15–16, and the scope discussion in Section 4 on p. 16.
