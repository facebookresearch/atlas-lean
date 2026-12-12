# PCP reduces to rectangular polyomino tileability

Given an instance $I$ of the Post correspondence problem, one can compute a finite set $\mathcal T_I$ of simply connected polyominoes such that translated copies of $\mathcal T_I$ tile some rectangle if and only if $I$ has a solution.

The construction applies the geometric Wang-to-polyomino encoding to the white-bordered generalized Wang tiles for $I$, with white edges replaced by straight outer boundaries and the corner zig-zags omitted. A solution therefore gives a polyomino tiling of a rectangle. Conversely, in a smallest rectangle tiled by $\mathcal T_I$, only border polyominoes touch the exterior and those polyominoes cannot occur in the interior; decoding the tiling gives a white-bordered generalized Wang tiling and hence a solution to $I$.

## Depends on

- [The Post correspondence problem](../../post-correspondence-problem/pcp.md)
- [Generalized Wang tiles](generalized-wang-tiles.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

- [Post correspondence reduces to white-bordered generalized Wang tilings](pcp-reduces-to-white-bordered-generalized-wang-tilings.md)
- [Tileability by rectangles, polyominoes and Wang tiles is linearly equivalent](tileability-by-rectangles-polyominoes-and-wang-tiles-is-linearly-equivalent.md)

## Sources

- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41, 2014, pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008); Corollary 3.3 and its proof in Section 3 of arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)).
