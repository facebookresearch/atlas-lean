# Intermediate real feasibility and counting equivalence

For every integer $k\ge 2$ and finite nonempty simple undirected graphs $G,H$,

$$
 \mathrm{ISO}(k-\tfrac12)\text{ for }G,H\text{ has a real solution}
 \quad\Longleftrightarrow\quad G\equiv_C^k H.
$$

The solution must be nonnegative. The right side means agreement on all counting sentences
using at most $k$ distinct variable names.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Intermediate real levels for graph isomorphism](real-half-levels.md)
- [Equivalence in $k$-variable counting logic](../pebble-games/counting-equivalence.md)

## Proof depends on

- [From counting equivalence to an intermediate solution](counting-solution.md)
- [Fractional isomorphism and two-variable counting logic](fractional-counting.md)
- [Good solutions of a compatibility equation](good-solutions.md)
- [The counting (bijective) $k$-pebble game](../pebble-games/bijective-game.md)
- [Counting logic and bijective play](../pebble-games/logical-characterizations/bijective-play.md)
- Local-isomorphism support, lifting to tuple coordinates and improvement of the support.

## Expansion

Separate $k=2$ from the argument using $\mathrm{Comp}(2)$: the latter equation is present
only for $k\ge 3$. For those higher levels split off the support lemma and the good solution
in tuple coordinates, then record how the stable classes supply II’s bijections. Source the
logical characterization of this game independently.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5.1.2, Theorem 5.9 and proof, p. 29; Lemma 5.3, pp. 24–25; Definitions 5.4 and 5.7 and Corollary 5.8, pp. 26–29; §4.1, Theorem 4.3, pp. 15–16.
