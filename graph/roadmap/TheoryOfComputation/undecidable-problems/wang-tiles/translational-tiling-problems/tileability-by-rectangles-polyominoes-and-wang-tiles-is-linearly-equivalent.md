# Tileability by rectangles, polyominoes and Wang tiles is linearly equivalent

Fix a class of tiles and a class of regions. Its *tileability problems* choose a finite tileset once and take a region as input. Such a class is *linearly reducible* to another when every fixed tileset $\mathcal T$ in the first class has a fixed tileset $\mathcal T'$ in the second and a linear-time map $f$ on input regions such that $\Gamma$ is $\mathcal T$-tileable if and only if $f(\Gamma)$ is $\mathcal T'$-tileable. The correspondence $\mathcal T\mapsto\mathcal T'$ need not be efficient or bijective. Two classes are *linearly equivalent* when each reduces to the other.

A polyomino here is a finite set of cells of the square grid whose union is simply connected, as in [generalized Wang tiles](generalized-wang-tiles.md).

**Lemma (Pak–Yang and Yang).** For finite regions, tileability with a fixed finite set of each of the following kinds of tiles is pairwise linearly equivalent:

1. rectangles;
2. polyominoes;
3. generalized Wang tiles;
4. Wang squares.

For cofinite regions, the last three classes are pairwise linearly equivalent.

For items 2–4, Yang's construction regards a polyomino as a generalized Wang tile with a monochromatic boundary, splits a generalized Wang tile into unit Wang squares by giving its internal edges fresh colors, and replaces the colored sides of each Wang square by matching binary-coded rectilinear dents and bumps on a large polyomino. Corner profiles force the polyominoes to align in one square grid and orientation. Pak and Yang prove the equivalence with rectangles for finite simply connected regions.

## Depends on

- [Generalized Wang tiles](generalized-wang-tiles.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- Igor Pak and Jed Yang, "Tiling simply connected regions with rectangles", *Journal of Combinatorial Theory, Series A* 120(7), 2013, pp. 1804–1816, doi:[10.1016/j.jcta.2013.06.008](https://doi.org/10.1016/j.jcta.2013.06.008).
- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41, 2014, pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008); Lemma A.1 and Appendix A of arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)).
