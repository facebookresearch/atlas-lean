# Complementary tileability around a fixed finite region is undecidable

For every fixed nonempty finite simply connected region $\Gamma \subseteq \mathbb Z^2$, no algorithm decides, from a finite tileset of simply connected polyominoes, whether the cofinite region $\mathbb Z^2 \setminus \Gamma$ is tiled by translates of those polyominoes.

A region, polyomino and tiling have the source's meanings: a region is a set of cells of $\mathbb Z^2$; a polyomino is a nonempty finite region whose union of closed unit squares is simply connected; and a tiling is an exact partition by integer translates, without rotations or reflections, as in [translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md).

**Theorem (Yang, Theorem 4.2).** Fix a nonempty finite simply connected region $\Gamma$. It is undecidable, given a finite tileset $\mathcal T$, whether $\mathbb Z^2\setminus\Gamma$ has a $\mathcal T$-tiling. In particular, this is undecidable when $\Gamma$ is one unit cell. The region is fixed once and for all and the finite *set* of tiles is the input; this is not a single-prototile result.

For the degenerate fixed region $\Gamma=\varnothing$, the question is the ordinary plane-tiling problem and is also undecidable. A finite $\Gamma$ cannot equal the whole ambient space. A tile may have more cells than $\Gamma$—indeed the one-cell reduction uses tiles much larger than its fixed hole—because copies cover the complement rather than fitting inside the removed region.

Simple connectivity cannot simply be dropped: the source observes that if a finite region has a one-cell hole in its interior, then its complement is tileable exactly when the input tileset contains the unit cell.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Complementary tileability by a fixed tileset is undecidable](fixed-tileset-complementary-tileability-is-undecidable.md)
- [Finite and cofinite tileability models are equivalent](wang-polyomino-tileability-equivalence.md)
- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)

## Expansion

For the fixed one-cell hole, it suffices to start from the simply connected regions $\Delta=\Gamma_x$ constructed for the fixed-tileset theorem. The source phrases the step for a general complementary-tileability instance $(\mathcal T,\Delta)$, although inserting $\Delta$ into a tileset presupposes that $\Delta$ itself is a tile. It encodes $\mathcal T\cup\{\Delta\}$ as grid-aligned polyominoes, doubles their scale and removes one cell from the encoded tile corresponding to $\Delta$. Grid alignment is intended to force that modified tile to occur exactly once around the missing cell, so the new tileset tiles $\mathbb Z^2$ minus one cell exactly when $\mathcal T$ tiles $\mathbb Z^2\setminus\Delta$.

For a prescribed nonempty simply connected $\Gamma$, the source chooses a large square $S$ containing $\Gamma$, scales a one-cell-hole instance to an $S$-sized hole, and adds one or two simply connected pieces covering $S\setminus\Gamma$. Those pieces are intended to interlock only with each other, reducing the fixed-cell problem to the fixed-$\Gamma$ problem.

The source labels this a sketch. It does not specify the removed cell or verify that the modified encoded tile remains simply connected, and for the general $\Gamma$ step it does not construct the interlocking pieces or give the grid-alignment argument excluding unintended placements. Those proof obligations are why this page remains not ready.

## Sources

- Jed Yang, “Rectangular tileability and complementary tileability are undecidable”, *European Journal of Combinatorics* 41 (2014), pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008). Numbering of the version read, arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)): Section 2, pp. 2–3 (regions, polyominoes and tilings); Section 4.2, Theorem 4.2 and its proof sketch, pp. 6–7; footnotes 7–8, p. 7 (the nonsimply-connected and empty-region cases).
