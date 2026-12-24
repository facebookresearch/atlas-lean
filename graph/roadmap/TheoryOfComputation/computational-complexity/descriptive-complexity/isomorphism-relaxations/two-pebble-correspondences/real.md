# Fractional isomorphism and the bijective two-pebble game

Let $G,H$ be finite nonempty simple undirected graphs with adjacency matrices $A,B$.
The following conditions are equivalent:

1. $G$ and $H$ are fractionally isomorphic.
2. The equation $AX=XB$ admits a good real solution $X$.
3. Player II has a winning strategy in the bijective two-pebble game on $G,H$ from the empty board.

The orders need not be assumed equal. A good real solution is doubly stochastic, with positive
entries throughout the matched blocks of its induced stable partitions and zeros elsewhere.
Corresponding classes have the same sizes and neighbor counts.

## Depends on

- [Finite simple graphs](../../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Fractional isomorphism and the system ISO](../fractional-isomorphism.md)
- [Good solutions of a compatibility equation](../good-solutions.md)
- [The counting (bijective) $k$-pebble game](../../pebble-games/bijective-game.md)

## Proof depends on

- [Fractional isomorphism and two-variable counting logic](../fractional-counting.md)
- [Counting logic and bijective play](../../pebble-games/logical-characterizations/bijective-play.md)
- Passage to a good doubly stochastic solution and the bijective strategy of Lemma 4.8.

## Expansion

Separate the support condition on the real matrix from the strategy invariant for matched
classes. Record how player II chooses a bijection before player I selects the new vertex.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §4.3, Corollary 4.9(a), p. 19, Definition 4.7 and Lemma 4.8, pp. 18–19;
  §4.1, Theorem 4.3, pp. 15–16.
