# Counting equivalence and equivalent stable partitions

Let $G,H$ be finite simple undirected graphs of the same positive order. They agree on all
sentences of two-variable counting logic if and only if there are partitions of their vertex
sets into nonempty classes $(D_i)_{i\in I}$ and $(D'_i)_{i\in I}$ such that:

- $|D_i|=|D'_i|$ for each $i$;
- for every $i,j$ there is a number $s_{ij}$ such that every vertex of $D_i$ has $s_{ij}$
  neighbors in $D_j$ and every vertex of $D'_i$ has $s_{ij}$ neighbors in $D'_j$.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Equivalence in $k$-variable counting logic](../pebble-games/counting-equivalence.md)
- [Common equitable colorings](../../../../ComputerScience/machine-learning/graph-neural-network-verification/is-common-equitable-coloring.md)

## Proof depends on

- [Vertex color refinement](../../../../ComputerScience/machine-learning/supervised-learning/message-passing-gnns-and-1-wl-color-refinement.md)
- [The counting (bijective) $k$-pebble game](../pebble-games/bijective-game.md)
- [Two-variable counting logic and vertex refinement](../pebble-games/logical-characterizations/vertex-refinement.md)
- [Counting logic and bijective play](../pebble-games/logical-characterizations/bijective-play.md)

## Expansion

Source the two characterizations separately. For the reverse implication record how II
maintains membership in corresponding classes while matching adjacency to the stationary pebble.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §4.1, pp. 14–15, stable partitions and Lemma 4.2.
