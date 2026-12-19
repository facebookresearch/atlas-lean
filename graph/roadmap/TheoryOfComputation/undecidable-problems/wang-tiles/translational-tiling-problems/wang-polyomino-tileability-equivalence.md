# Finite-region tileability models are equivalent

For fixed finite tilesets, tileability of finite regions is linear-time equivalent in four models: axis-aligned rectangles, ordinary polyominoes, generalized Wang tiles and unit Wang squares.

A generalized Wang tile is a finite simply connected polyomino whose unit boundary edges carry colors, with adjacent tiles required to have matching colors. A Wang square is the one-cell case. Ordinary polyominoes match by shape alone, and all models use translations only. The ordinary model is the planar case of [translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md); [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md) gives the unit-square matching convention.

**Tileability Equivalence Lemma (finite-region part of Yang, Lemma A.1).** In each reduction a fixed finite tileset in the source model is transformed into a fixed finite tileset in the target model, and the input finite region is transformed by a map linear in its finite description. The source region is tileable exactly when its image is tileable. “Equivalent” therefore means equivalence of the decision problems under region transformations, not that the same subset of $\mathbb Z^2$ is used unchanged in every model. The transformation of the fixed tileset need not be linear-time or bijective.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)

## Expansion

An ordinary polyomino is a generalized Wang tile with a monochromatic boundary. A generalized Wang tile is split into Wang squares by assigning fresh colors to its interior edges so that the squares must reassemble. In the other direction, each colored edge of a Wang square is replaced by a binary-coded rectilinear zig-zag; corner zig-zags force all encoded polyominoes onto one dilated square grid and in one orientation, while the edge zig-zags enforce color matching. The rectangle equivalence for finite regions is delegated to Pak and Yang. A complete proof requires pages for these reductions.

## Remarks

The source's claims beyond the statement above. “For cofinite regions, the last three are linear time equivalent,” where the last three models are polyominoes, generalized Wang tiles and Wang squares (Yang, Lemma A.1, Appendix A, pp. 14–15). The proof concludes only that the geometric construction “clearly works for tiling finite or cofinite regions instead of the plane as well”; it gives no transformation of the finite complement and no proof that a prescribed colored boundary is preserved. The cofinite clause is therefore recorded here as a source claim rather than promoted to this page's statement.

## Sources

- Jed Yang, “Rectangular tileability and complementary tileability are undecidable”, *European Journal of Combinatorics* 41 (2014), pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008). Numbering of the version read, arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)): Appendix A, the reduction definition and Lemma A.1 with its proof, pp. 14–15.
