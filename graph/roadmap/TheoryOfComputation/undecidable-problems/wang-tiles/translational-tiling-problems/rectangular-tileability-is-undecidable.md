# Whether polyominoes tile some rectangle is undecidable

No algorithm decides, given a finite set of polyominoes, whether translated copies of them tile some rectangle; this stays undecidable for sets of $19$ polyominoes.

Following the source, a *region* is a subset of $\mathbb Z^2$, viewed as a union of closed unit squares centered at its points; a *tile* (polyomino) is a finite region whose shape is simply connected, and a *tileset* $\mathcal T$ is a finite set of tiles. A $\mathcal T$-*tiling* of a region $\Gamma$ is a partition of $\Gamma$ into translated copies of tiles of $\mathcal T$ (no rotations or reflections), as in [translational tilings](translational-tilings-by-finitely-many-tiles.md).

**Theorem (Yang).** *Rectangular tileability* is undecidable: there is no algorithm that, given a tileset $\mathcal T$, decides whether some rectangle $[n\times m]$, $n,m\ge1$, is $\mathcal T$-tileable. The problem remains undecidable for tilesets of exactly $19$ polyominoes.

The rectangle is not part of the input: for a fixed rectangle the question is a finite search, and for a fixed tileset, tileability of a given $[n\times m]$ rectangle can be decided in time $O(\log n+\log m)$ (Lam, Miller and Pak, as recalled in the source).

The unbounded reduction is [the computable reduction from PCP to rectangular polyomino tileability](pcp-reduces-to-rectangular-polyomino-tileability.md). For the fixed bound, first cut each generalized Wang tile produced by the PCP reduction into unit Wang squares, assigning fresh nonwhite colors to its internal edges. Those colors force the unit squares of each $1\times r$ bar to reassemble, while the exterior white edges remain unchanged, so white-bordered rectangular tilings stay in correspondence. The source then applies the [nineteen-polyomino bordered simulation](nineteen-polyominoes-simulate-white-bordered-wang-tilings.md) to those Wang squares.

## Depends on

- [Generalized Wang tiles](generalized-wang-tiles.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Post correspondence reduces to white-bordered generalized Wang tilings](pcp-reduces-to-white-bordered-generalized-wang-tilings.md)
- [PCP reduces to rectangular polyomino tileability](pcp-reduces-to-rectangular-polyomino-tileability.md)
- [Tileability by polyominoes and Wang tiles is linearly equivalent](tileability-by-polyominoes-and-wang-tiles-is-linearly-equivalent.md)
- [Nineteen polyominoes simulate white-bordered Wang tilings](nineteen-polyominoes-simulate-white-bordered-wang-tilings.md)

## Sources

- Jed Yang, "Rectangular tileability and complementary tileability are undecidable", *European Journal of Combinatorics* 41, 2014, pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008); Theorem 1.2, Section 2, Corollary 3.3 and Theorem 3.5 in arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)); Theorem 1.3 for the fixed-rectangle contrast.
