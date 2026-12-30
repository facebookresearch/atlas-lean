# Stable vertex colors and counting with two variables

Let $G$ and $H$ be finite nonempty simple undirected graphs. Regard each as a structure
whose only relation is its symmetric, irreflexive adjacency relation. In $C^2$, first-order
logic with equality and counting, at most two variable names may occur, free or bound,
and either may be reused. For an integer $m\ge 0$, the quantifier $\exists^{\ge m}x$
requires at least $m$ distinct vertices to satisfy its formula as values of $x$, keeping
the other variable fixed.

Start all vertices of the disjoint union of $G$ and $H$ in one shared color. In each
round, two vertices receive the same new color exactly when they have the same old color
and the same number of neighbors of each old color. Use this rule across the two graphs
as well as within each one. Stop when the partition no longer splits.

Then $G$ and $H$ satisfy the same $C^2$ sentences if and only if every stable color class
$D$ satisfies

$$
|D\cap V(G)|=|D\cap V(H)|.
$$

A class absent from one graph has multiplicity zero there. The orders of the graphs need
not be assumed equal.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Equivalence in $k$-variable counting logic](../pebble-games/counting-equivalence.md)
- [Vertex color refinement](../../../../ComputerScience/machine-learning/supervised-learning/message-passing-gnns-and-1-wl-color-refinement.md)

## Proof depends on

- [Persistence of a stable partition](../../../../ComputerScience/machine-learning/graph-neural-network-verification/wl-color-eq-iff-of-stabilizes.md)
- [Common equitable colorings](../../../../ComputerScience/machine-learning/graph-neural-network-verification/is-common-equitable-coloring.md)
- [All-round color agreement and common equitable colorings](../../../../ComputerScience/machine-learning/graph-neural-network-verification/wl-colors-forall-eq-iff-exists-is-common.md)

## Related topics

- [The vertex-refinement comparison in the pebble games account](../pebble-games/logical-characterizations/vertex-refinement.md)

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844, in the numbering of arXiv:1204.1990v3,
  §2, p. 5, stable coloring and Theorem 2.3 (not read; unverified).
