# Tileability by polyominoes and Wang tiles is linearly equivalent

Fix a class of tiles and a class of regions. Its *tileability problems* choose a finite tileset once and take a region as input. Such a class is *linearly reducible* to another when every fixed tileset $\mathcal T$ in the first class has a fixed tileset $\mathcal T'$ in the second and a linear-time map $f$ on input regions such that $\Gamma$ is $\mathcal T$-tileable if and only if $f(\Gamma)$ is $\mathcal T'$-tileable. The correspondence $\mathcal T\mapsto\mathcal T'$ need not be efficient or bijective. Two classes are *linearly equivalent* when each reduces to the other.

**Claim (Yang).** For finite regions, tileability by tiles in Yang's sense (finite regions with simply connected shape), by generalized Wang tiles and by Wang squares is pairwise linearly equivalent. For cofinite regions, the same three classes are pairwise linearly equivalent.

The source proposes regarding an uncolored tile as a generalized Wang tile with a monochromatic boundary, splitting a generalized Wang tile into unit Wang squares by giving its internal edges fresh colors, and replacing colored Wang-square sides by matching binary-coded rectilinear dents and bumps on larger polyominoes.

## Depends on

- [Generalized Wang tiles](generalized-wang-tiles.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Expansion

The cited Appendix A leaves the behavior at the region boundary unresolved under the pages' present tiling convention: a fresh interior color exposed on the boundary need not force split Wang squares to reassemble, and the dent-and-bump encoding must be shown to fit the transformed region's boundary. A complete expansion must specify a boundary-color convention or a region map that closes both gaps, and must reconcile Yang's simply connected *tiles*, which need not be edge-connected, with the folder's ordinary edge-connected polyominoes. Pak and Yang's Lemma 3.1 proves an equivalence for simply connected finite regions with prescribed Wang boundary colors and may supply the precise starting convention.

## Sources

- Igor Pak and Jed Yang, "Tiling simply connected regions with rectangles", *Journal of Combinatorial Theory, Series A* 120(7), 2013, pp. 1804–1816, doi:[10.1016/j.jcta.2013.06.008](https://doi.org/10.1016/j.jcta.2013.06.008); Section 2.2 and Lemma 3.1 in arXiv:1305.2796.
- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41, 2014, pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008); Lemma A.1 and Appendix A of arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)).
