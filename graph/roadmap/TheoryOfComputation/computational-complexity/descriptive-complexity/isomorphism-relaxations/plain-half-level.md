# Intermediate Boolean feasibility and plain equivalence

For every integer $k\ge 2$ and finite nonempty simple undirected graphs $G,H$,

$$
 \mathrm{B\text{-}ISO}(k-\tfrac12)\text{ for }G,H\text{ has a Boolean solution}
 \quad\Longleftrightarrow\quad G\equiv_L^k H.
$$

The right side is agreement on all first-order sentences without counting using at most
$k$ distinct variable names. The orders of the graphs need not agree.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Intermediate Boolean levels for graph isomorphism](boolean-half-levels.md)
- [Equivalence in $k$-variable first-order logic](../pebble-games/variable-equivalence.md)

## Proof depends on

- [Boolean isomorphism and two-variable first-order logic](boolean-plain.md)
- [Good solutions of a compatibility equation](good-solutions.md)
- [The plain $k$-pebble game](../pebble-games/plain-game.md)
- [First-order logic and plain play](../pebble-games/logical-characterizations/plain-play.md)
- The support and tuple-lifting arguments in Boolean arithmetic.

## Expansion

Separate the two-variable case from the use of level-two compatibility at higher levels.
For the latter split off Definition 5.22 and Lemma 5.23, and check the responses in each
coordinate against Boolean stability. Source the plain game characterization separately.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.3, Theorem 5.20, p. 48, with the Boolean lifting, Definition 5.22, Lemma 5.23 and proof on pp. 49–50; §4.2, Theorem 4.6, p. 17.
