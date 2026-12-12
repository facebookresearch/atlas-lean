# Translational tiling of three-dimensional space with four polycubes is undecidable

No algorithm decides, given a set of four polycubes, whether translated copies of them tile three-dimensional space.

A tile is a finite subset of $\mathbb{Z}^n$, identified with the union of its closed unit cubes; a *polycube* is a nonempty finite face-connected tile in $\mathbb{Z}^3$. A set of tiles *tiles* $\mathbb{Z}^n$ when $\mathbb{Z}^n$ is the disjoint union of translates of the tiles, as for [translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md); rotations and reflections are not allowed.

**Theorem.** Translational tiling of three-dimensional space with a set of four polycubes is undecidable.

This improves the bound of [five polycubes](translational-tiling-of-z3-by-five-polycubes-is-undecidable.md). The number of tiles is fixed at four and their shapes are the input.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Polycube](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)

## Expansion

From a set of Wang tiles with at least two tiles the source builds four polycubes — an encoder, two linkers and a filler — out of $10 \times 10 \times 10$ building blocks whose bumps and dents are given in the figures of Sections 2.1 and 2.2. Section 2.3 then shows the equivalence: the four polycubes tile $\mathbb{Z}^3$ if and only if the Wang tiles tile the plane, through the facts that the linkers must be used and form a lattice (Facts 1 and 2) and that the encoders placed in its gaps read off a valid Wang tiling. A good expansion gives the construction a page of its own and that equivalence a page, which needs the figures of the published version.

## Sources

- C. Yang and Z. Zhang, "Undecidability of translational tiling with three tiles", *Mathematics of Computation*, published online 2026, doi:[10.1090/mcom/4290](https://doi.org/10.1090/mcom/4290); read in arXiv:2412.10646v1 ([arXiv](https://arxiv.org/abs/2412.10646v1)), whose numbering is used and whose published numbering and text were not checked: Theorem 2, stated in Section 1 and proved in Section 2.
