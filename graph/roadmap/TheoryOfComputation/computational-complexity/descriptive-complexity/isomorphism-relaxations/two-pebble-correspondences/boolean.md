# Boolean isomorphism and the plain two-pebble game

Let $G,H$ be finite nonempty simple undirected graphs, possibly of different orders. Write
$A,B$ for their adjacency matrices and $A^c,B^c$ for those of their loop-free complements.
The following conditions are equivalent:

1. $G$ and $H$ are Boolean isomorphic.
2. The equations $AX=XB$ and $A^cX=XB^c$ admit a simultaneous good Boolean solution $X$.
3. Player II has a winning strategy in the plain two-pebble game on $G,H$ from the empty board.

Use OR for addition and AND for multiplication. The same matrix must be good for both
equations: it has no zero row or column and is one precisely on the matched blocks of its
induced partitions, with Boolean stability and matching for both relations.

## Depends on

- [Finite simple graphs](../../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Boolean isomorphism and the system B-ISO](../boolean-isomorphism.md)
- [Good solutions of a compatibility equation](../good-solutions.md)
- [The plain $k$-pebble game](../../pebble-games/plain-game.md)

## Proof depends on

- [Back-and-forth systems for the plain two-pebble game on graphs](back-and-forth-systems-for-the-plain-two-pebble-game.md), for the equivalence of 3 with the existence of a relation with three conditions
- [Boolean solutions of B-ISO are the indicator matrices of back-and-forth systems](boolean-solutions-and-back-and-forth-systems.md), for the equivalence of 1 with the same condition
- [The largest back-and-forth system is a union of matched blocks](the-largest-back-and-forth-system.md), for the passage from 1 to 2

## Related results

- [Boolean isomorphism and two-variable first-order logic](../boolean-plain.md) and [First-order logic and plain play](../../pebble-games/logical-characterizations/plain-play.md): the same equivalence through two-variable logic

## Expansion

The support condition for the two equations together and the separate obligations of player II have pages of their own, listed under Proof depends on. What is left is the comparison with the source.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §4.3, Corollary 4.9(b), p. 19, Definition 4.7 and Lemma 4.8, pp. 18–19;
  §4.2, Theorem 4.6, pp. 17–18.
