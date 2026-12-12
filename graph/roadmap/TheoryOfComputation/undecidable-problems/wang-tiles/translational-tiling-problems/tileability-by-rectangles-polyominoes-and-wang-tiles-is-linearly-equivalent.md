# Tileability by rectangles, polyominoes and Wang tiles is linearly equivalent

Fix a class of tiles and a class of finite regions. Its *tileability problems* choose a finite tileset once and take a region as input. Such a class is *linearly reducible* to another when every fixed tileset in the first class has a fixed tileset in the second and a linear-time map on input regions that preserves tileability; two classes are *linearly equivalent* when each reduces to the other.

A *generalized Wang tile* is a finite simply connected union of cells of the square grid whose unit boundary edges carry colors. Translated copies tile a region when they partition it and colors agree along every shared boundary edge.

**Lemma (Yang).** For finite regions, tileability with a fixed finite set of each of the following kinds of tiles is pairwise linearly equivalent:

1. rectangles;
2. polyominoes;
3. generalized Wang tiles;
4. Wang squares.

For cofinite regions, the last three classes are pairwise linearly equivalent.

The reductions regard a polyomino as a generalized Wang tile with a monochromatic boundary, split a generalized Wang tile into unit Wang squares by giving its internal edges fresh colors, and replace the colored sides of each Wang square by matching binary-coded rectilinear dents and bumps on a large polyomino. Corner profiles force the polyominoes to align in one square grid and orientation.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Polycube](../../../../Combinatorics/tilings-board-placements/fixed-polycubes/is-polycube-cells.md)

## Proof depends on

None.

## Sources

- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41, 2014, pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008); Lemma A.1 and Appendix A in arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)).
