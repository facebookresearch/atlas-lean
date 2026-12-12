# Translational tiling of four-dimensional space with three tiles is undecidable

No algorithm decides, given a set of three polyhypercubes, whether translated copies of them tile four-dimensional space.

A tile is a finite subset of $\mathbb{Z}^n$, identified with the union of its closed unit cubes; a *polyhypercube* is a nonempty finite face-connected tile in $\mathbb{Z}^4$. A set of tiles *tiles* $\mathbb{Z}^n$ when $\mathbb{Z}^n$ is the disjoint union of translates of the tiles, as for [translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md); rotations and reflections are not allowed.

**Theorem.** Translational tiling of four-dimensional space with a set of three polyhypercubes is undecidable.

This improves the bound of [four polyhypercubes](tiling-z4-with-4-polyhypercubes-is-undecidable.md). The source proves it by lifting the three-dimensional tile set of its four-polycube theorem to four dimensions, reading the fourth coordinate as time, which reduces the number of tiles by one.

Translational tiling is decidable in dimension $1$ and for a single tile in the plane. Whether it is undecidable for a single tile in some fixed dimension was open when the source appeared; Greenfeld and Tao had shown that, with the dimension $d \ge 3$ part of the input, it is undecidable whether a single finite tile tiles a given periodic subset of $\mathbb{Z}^d$ ([translational monotiling of periodic subsets](translational-monotiling-of-periodic-subsets-of.md)).

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Polycube](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)

## Expansion

The source reduces Wang's domino problem directly. Sections 3.1 and 3.2 lift the three-dimensional construction of Section 2 to four dimensions, reading the fourth coordinate as time: new four-dimensional building blocks give three polyhypercubes in place of four polycubes. Section 3.3 then shows that those three tiles tile $\mathbb{Z}^4$ if and only if the Wang tiles tile the plane, reusing the arguments of Section 2 for the linkers and the encoders. A good expansion gives the lifted construction a page and that equivalence a page; both rest on the three-dimensional construction and need the figures of the published version. The presence and numbering of the three-dimensional theorem in the published version are unchecked here, though the published abstract confirms the four-dimensional one, and the authors have a later unrefereed preprint on three polycubes in three dimensions.

## Sources

- C. Yang and Z. Zhang, "Undecidability of translational tiling with three tiles", *Mathematics of Computation*, published online 2026, doi:[10.1090/mcom/4290](https://doi.org/10.1090/mcom/4290); read in arXiv:2412.10646v1 ([arXiv](https://arxiv.org/abs/2412.10646v1)), whose numbering is used and whose published numbering and text were not checked: Theorem 1, stated in Section 1 and proved in Section 3, and the survey of known cases in Section 1.
