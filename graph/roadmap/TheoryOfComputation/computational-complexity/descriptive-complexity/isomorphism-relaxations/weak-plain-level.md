# Integer Boolean levels and the weak plain game

This comparison concerns the integer level $\mathrm{B\text{-}ISO}(k-1)$ and weak plain
$k$-pebble play from the empty position on two finite nonempty simple undirected graphs,
for integers $k\ge 2$. The two graphs may have different orders.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Integer-indexed Boolean levels for graph isomorphism](boolean-levels.md)
- [Weak $k$-pebble equivalence without counting](../pebble-games/weak-plain-game.md)

## Proof depends on

- [Boolean isomorphism and the system B-ISO](boolean-isomorphism.md)
- [Good solutions of a compatibility equation](good-solutions.md)
- A checked correspondence between the round conditions and the two compatibility equations.

## Expansion

Before stating the equivalence, settle exactly what the reply must preserve about a pair
that leaves the position. Compare the adjacency check in step 3 on p. 48 with the local
isomorphism test on the new position and the two equations for edges and complement edges.
Separate the case $k=2$ from the range $k\ge 3$ of Lemma 5.24.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.3, pp. 47–48, display B-ISO(k − 1), rules of the weak game and Theorem 5.21; pp. 51–52, Lemma 5.24 and the proof of Theorem 5.21.
