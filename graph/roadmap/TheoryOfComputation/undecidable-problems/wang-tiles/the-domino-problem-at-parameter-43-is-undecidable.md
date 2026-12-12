# The domino problem at Wang tile parameter 43 is undecidable

For every fixed integer $k \ge 43$, no algorithm decides whether a Wang tile set of parameter exactly $k$ tiles the plane.

**Theorem.** Let $k \ge 43$ be fixed. The domino problem restricted to finite sets $T$ of [Wang tiles](wang-tiles-and-valid-tilings.md) with [color deficiency](color-deficiency-of-a-wang-tile-set.md) $\delta(T)=k$ is undecidable. Tiles may only be translated, not rotated or reflected. Thus $43$ counts the excess of the number of tiles over the largest number of colors used in any one direction; it is neither a bound on the number of tiles nor a bound on the number of colors.

The value $43$ is not sharp: [the domino problem is already undecidable at color deficiency 25](the-domino-problem-is-undecidable-for-wang-tile.md). At the other known end, [the problem at color deficiency at most one is decidable](the-domino-problem-at-parameter-at-most-one-is-decidable.md).

## Depends on

- [Color deficiency of a Wang tile set](color-deficiency-of-a-wang-tile-set.md)

## Proof depends on

- [Wang bars reduce to Wang tile sets of parameter at most k − 1](wang-bars-reduce-to-wang-tile-sets-of-bounded-parameter.md)
- [The tiling problem for 44 Wang bars is undecidable](the-tiling-problem-for-44-wang-bars-is-undecidable.md)

## Expansion

The $44$-bar reduction followed by the bar-to-tile conversion produces a nonempty Wang tile set $T$ with $\delta(T)=d\le43$. To raise its color deficiency by one without changing tileability, choose an east color already used by $T$ and add two unusable tiles. Give both tiles the same fresh north, south and west colors, with those three colors pairwise distinct; give one tile a fresh east color and the other the chosen existing east color. The fresh north color occurs on no south side, so neither new tile can occur in a valid tiling. Every directional color count rises by one while the number of tiles rises by two, so $\delta$ rises from $d$ to $d+1$. Repeating this computable padding reaches exactly $43$, and then any fixed $k\ge43$.

## Sources

- E. Jeandel and N. Rolin, "Fixed Parameter Undecidability for Wang Tilesets", in E. Formenti (ed.), *Proceedings AUTOMATA and JAC 2012*, Electronic Proceedings in Theoretical Computer Science 90, 2012, pp. 69–85, doi:[10.4204/EPTCS.90.6](https://doi.org/10.4204/EPTCS.90.6); Theorem 1.2 on p. 72, Theorem 2.1 and its proof on pp. 73–74, and Theorem 3.1 with Corollary 3.1 on p. 82 (numbering of arXiv:1208.2769v1).
