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

- [Boolean isomorphism and two-variable first-order logic](../boolean-plain.md)
- [First-order logic and plain play](../../pebble-games/logical-characterizations/plain-play.md)
- Passage to a simultaneous good Boolean solution and the plain strategy of Lemma 4.8.

## Expansion

Record how the support condition is obtained for the two equations together. Separate the
strategy obligations for equality, adjacency and adjacency in the loop-free complement.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §4.3, Corollary 4.9(b), p. 19, Definition 4.7 and Lemma 4.8, pp. 18–19;
  §4.2, Theorem 4.6, pp. 17–18.
