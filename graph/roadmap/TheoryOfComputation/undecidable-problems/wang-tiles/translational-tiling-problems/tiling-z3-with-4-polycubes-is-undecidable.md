# Translational tiling of three-dimensional space with four polycubes is undecidable

No algorithm decides, given a set of four polycubes, whether translated copies of them tile three-dimensional space.

A tile is a finite subset of $\mathbb{Z}^n$, identified with the union of its closed unit cubes; a *polycube* is a nonempty finite face-connected tile in $\mathbb{Z}^3$. A set of tiles *tiles* $\mathbb{Z}^n$ when $\mathbb{Z}^n$ is the disjoint union of translates of the tiles, as for [translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md); rotations and reflections are not allowed.

**Theorem.** Translational tiling of three-dimensional space with a set of four polycubes is undecidable.

This improves the bound of [five polycubes](tiling-z3-with-5-polycubes-is-undecidable.md). The number of tiles is fixed at four and their shapes are the input.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Polycube](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)

## Sources

- C. Yang and Z. Zhang, "Undecidability of translational tiling with three tiles", *Mathematics of Computation*, published online 2026, doi:[10.1090/mcom/4290](https://doi.org/10.1090/mcom/4290); read in arXiv:2412.10646v1 ([arXiv](https://arxiv.org/abs/2412.10646v1)), whose numbering is used and whose published numbering and text were not checked: Theorem 2, stated in Section 1 and proved in Section 2.
