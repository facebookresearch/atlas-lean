# Complementary tileability by a fixed tileset is undecidable

There is a fixed finite set of simply connected polyominoes for which no algorithm decides, from a finite region $\Gamma \subseteq \mathbb Z^2$, whether the cofinite region $\mathbb Z^2 \setminus \Gamma$ is tiled by translates of those polyominoes.

Following the source, a *region* is a subset of $\mathbb Z^2$, viewed as the union of its closed unit squares, and a *polyomino* is a nonempty finite region whose geometric shape is simply connected. A tiling is an exact partition into integer translates of members of the tileset: rotations and reflections are not allowed, no two copies overlap in a cell, every cell of the complement is covered, and no removed cell is covered. This is the planar instance of [translational tiling by finitely many tiles](translational-tilings-by-finitely-many-tiles.md), with the additional simply connected condition on each tile.

**Theorem (Yang, Theorem 4.1).** There is one fixed finite tileset $\mathcal T$ such that the predicate

$$
\Gamma \longmapsto \text{“$\mathbb Z^2 \setminus \Gamma$ has a $\mathcal T$-tiling”}
$$

is undecidable on finite regions $\Gamma$. The result concerns a fixed *set* of tiles, not a single prototile; only the finite hole $\Gamma$ is input.

The input class includes $\Gamma=\varnothing$, when the region to tile is the whole plane, although the reduction uses nonempty regions $\Gamma_x$. A finite $\Gamma$ can never equal the ambient space $\mathbb Z^2$. There is no comparison required between the area of a tile and $|\Gamma|$: the copies tile the infinite complement and merely have to avoid the removed cells.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem is undecidable by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Wang tiles computably emulate Turing machines](wang-tiles-emulate-turing-machines.md)
- [Finite and cofinite tileability models are equivalent](wang-polyomino-tileability-equivalence.md)

## Expansion

Fix a universal Turing machine $M$. From an input word $x=x_1\cdots x_r$, the reduction constructs a finite region $\Gamma_x$ whose lower boundary carries $x$ and the start state. A fixed set of Wang machine tiles fills the lower half-plane exactly when the computation of $M$ on $x$ does not halt; fixed initialization tiles extend the tape with blanks in both directions and fixed upper tiles fill the upper half-plane. The Wang tiles and the input boundary are then converted to ordinary polyominoes. Thus $\mathbb Z^2\setminus\Gamma_x$ is tileable by one fixed tileset exactly when $M$ has a nonhalting computation on $x$.

## Sources

- Jed Yang, “Rectangular tileability and complementary tileability are undecidable”, *European Journal of Combinatorics* 41 (2014), pp. 20–34, doi:[10.1016/j.ejc.2014.03.008](https://doi.org/10.1016/j.ejc.2014.03.008). Numbering of the version read, arXiv:1212.3380v1 ([arXiv](https://arxiv.org/abs/1212.3380v1)): Section 2, pp. 2–3 (regions, tilesets and exact translational tilings); Section 4.1, Theorem 4.1 and its proof, p. 6; Theorem 1.1, p. 1.
