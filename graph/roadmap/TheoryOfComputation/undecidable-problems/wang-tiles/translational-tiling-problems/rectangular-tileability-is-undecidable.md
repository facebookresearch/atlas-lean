# Whether polyominoes tile some rectangle is undecidable

No algorithm decides, given a finite set of polyominoes, whether translated copies of them tile some rectangle; this stays undecidable for sets of $19$ polyominoes.

Following the folder's convention, a *polyomino* is a nonempty finite set of cells in $\mathbb Z^2$ connected through shared edges. The constructions cited below produce simply connected polyominoes. A $\mathcal T$-*tiling* of a region $\Gamma$ is a partition of $\Gamma$ into translated copies of polyominoes in the finite set $\mathcal T$ (no rotations or reflections), as in [translational tilings](translational-tilings-by-finitely-many-tiles.md).

**Theorem (Yang).** *Rectangular tileability* is undecidable: there is no algorithm that, given a tileset $\mathcal T$, decides whether some rectangle $[n\times m]$, $n,m\ge1$, is $\mathcal T$-tileable. The problem remains undecidable for tilesets of exactly $19$ polyominoes.

The rectangle is not part of the input: for a fixed rectangle the question is a finite search, and for a fixed tileset, tileability of a given $[n\times m]$ rectangle can be decided in time $O(\log n+\log m)$ (Lam, Miller and Pak, as recalled in the source).

The source's unbounded route is [the reduction from the Post correspondence problem to rectangular polyomino tileability](pcp-reduces-to-rectangular-polyomino-tileability.md). Its [white-bordered generalized-Wang prerequisite](pcp-reduces-to-white-bordered-generalized-wang-tilings.md) uses a printed border construction that does not force a nonempty encoded interior and does not handle empty words; [issue #52860](https://github.com/facebookresearch/atlas-lean/issues/52860) records the concrete gap. The correspondence problem is undecidable already for $7$ pairs over a binary alphabet, so the source's count of the tiles in this reduction gives the bound $80$. For $19$ tiles, the source next cuts each bar of length $r$ produced by the reduction into unit Wang squares, assigning fresh nonwhite colors to its internal edges. Those colors are intended to force the squares of each bar to reassemble while preserving its exterior white edges. The source then applies the [nineteen-polyomino bordered simulation](nineteen-polyominoes-simulate-white-bordered-wang-tilings.md).

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Generalized Wang tiles](generalized-wang-tile.md)
- [The Post correspondence problem reduces to white-bordered generalized Wang tilings](pcp-reduces-to-white-bordered-generalized-wang-tilings.md)
- [Tileability by tiles in Yang's sense and Wang tiles is linearly equivalent](tileability-by-polyominoes-and-wang-tiles-is-linearly-equivalent.md)
- [The Post correspondence problem reduces to rectangular polyomino tileability](pcp-reduces-to-rectangular-polyomino-tileability.md)
- [Nineteen polyominoes simulate white-bordered Wang tilings](nineteen-polyominoes-simulate-white-bordered-wang-tilings.md)

## Sources

- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41, 2014, pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008); Theorem 1.2, Section 2, Corollary 3.3 and Theorem 3.5 in arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)); Theorem 1.3 for the fixed-rectangle contrast.
