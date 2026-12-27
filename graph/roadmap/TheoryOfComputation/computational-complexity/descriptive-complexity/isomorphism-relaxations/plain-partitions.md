# Plain equivalence and Boolean bi-stable partitions

Let $G,H$ be finite nonempty simple undirected graphs, possibly of different orders. They
agree on all two-variable first-order sentences without counting if and only if their vertex
sets have partitions into nonempty classes $(D_i)_{i\in I}$ and $(D'_i)_{i\in I}$ with the
following property.

For every $i,j$, compare any $a\in D_i$ and $b\in D'_i$. Vertex $a$ has a neighbor in $D_j$
exactly when $b$ has one in $D'_j$. Also, $a$ has a **distinct** nonneighbor in $D_j$ exactly
when $b$ has a distinct nonneighbor in $D'_j$. There is no matching-size condition on the classes.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Equivalence in $k$-variable first-order logic](../pebble-games/variable-equivalence.md)

## Proof depends on

- [The plain $k$-pebble game](../pebble-games/plain-game.md)
- [First-order logic and plain play](../pebble-games/logical-characterizations/plain-play.md)

## Expansion

Source this game characterization independently. Distinguish equality, adjacency and
adjacency in the loop-free complement when matching a move into a specified class.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §4.2, p. 16, Boolean bi-stability, b-equivalence and Lemma 4.4.
