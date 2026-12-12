# Finite and cofinite tileability models are equivalent

For fixed finite tilesets, tileability of finite regions is linear-time equivalent in four models: axis-aligned rectangles, ordinary polyominoes, generalized Wang tiles and unit Wang squares. For cofinite regions, the last three models—but not rectangles—are linear-time equivalent.

A generalized Wang tile is a finite simply connected polyomino whose unit boundary edges carry colors, with adjacent tiles required to have matching colors. A Wang square is the one-cell case. Ordinary polyominoes match by shape alone, and all models use translations only. The ordinary model is the planar case of [translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md); [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md) gives the unit-square matching convention.

**Tileability Equivalence Lemma (Yang, Lemma A.1).** In each reduction a fixed finite tileset in the source model is transformed into a fixed finite tileset in the target model, and the input finite or cofinite region is transformed by a map linear in its finite description. The source region is tileable exactly when its image is tileable. “Equivalent” therefore means equivalence of the decision problems under region transformations, not that the same subset of $\mathbb Z^2$ is used unchanged in every model. The transformation of the fixed tileset need not be linear-time or bijective.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)

## Expansion

An ordinary polyomino is a generalized Wang tile with a monochromatic boundary. A generalized Wang tile is split into Wang squares by assigning fresh colors to its interior edges so that the squares must reassemble. In the other direction, each colored edge of a Wang square is replaced by a binary-coded rectilinear zig-zag; corner zig-zags force all encoded polyominoes onto one dilated square grid and in one orientation, while the edge zig-zags enforce color matching. The same geometric construction is asserted to work for finite and cofinite regions. The rectangle equivalence for finite regions is delegated to Pak and Yang.

The appendix gives the zig-zag construction and then says that it “clearly works” for finite and cofinite regions, without specifying the full region transformation at boundaries. It also imports the rectangle case from another paper. A complete proof therefore still needs pages for these reductions, so this page remains not ready.

## Sources

- Jed Yang, “Rectangular tileability and complementary tileability are undecidable”, *European Journal of Combinatorics* 41 (2014), pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008). Numbering of the version read, arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)): Appendix A, the reduction definition and Lemma A.1 with its proof, pp. 14–15, especially the finite/cofinite distinction in the lemma and the grid-alignment conclusion at the end of the proof.
