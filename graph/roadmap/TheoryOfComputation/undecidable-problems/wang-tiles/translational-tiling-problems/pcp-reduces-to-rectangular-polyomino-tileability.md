# The Post correspondence problem reduces to rectangular polyomino tileability

Given an instance $I$ of the Post correspondence problem, one can compute a finite set $\mathcal T_I$ of edge-connected polyominoes, each simply connected, such that translated copies of $\mathcal T_I$ tile some rectangle if and only if $I$ has a solution.

The source proposes applying a geometric Wang-to-polyomino encoding to the white-bordered generalized Wang tiles for $I$, replacing white edges by straight outer boundaries and omitting the corner zig-zags. An intended white-bordered tiling therefore gives a polyomino tiling of a rectangle.

## Depends on

- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

- [Generalized Wang tiles](generalized-wang-tiles.md)
- [The Post correspondence problem reduces to white-bordered generalized Wang tilings](pcp-reduces-to-white-bordered-generalized-wang-tilings.md)
- [Tileability by tiles in Yang's sense and Wang tiles is linearly equivalent](tileability-by-polyominoes-and-wang-tiles-is-linearly-equivalent.md)

## Expansion

A complete proof must first supply a correct white-bordered generalized-Wang reduction, including its handling of empty words; the printed border-frame failure is recorded in [issue #52860](https://github.com/facebookresearch/atlas-lean/issues/52860). It must then give an explicit computable straight-boundary encoding of the computed generalized Wang tileset and prove that every rectangular polyomino tiling decodes to a nonempty white-bordered generalized Wang tiling, rather than to a frame with no encoded PCP sequence.

## Sources

- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41, 2014, pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008); Corollary 3.3 and its proof in Section 3 of arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)).
