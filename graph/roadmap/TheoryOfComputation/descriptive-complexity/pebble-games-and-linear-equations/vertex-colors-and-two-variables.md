# Vertex color refinement characterizes two-variable counting equivalence

Start all vertices of two disjoint finite simple graphs $G,H$ with the same color. Repeatedly refine each vertex color by the counts of neighbors of every old color, using the same colors for both graphs. Then $G$ and $H$ satisfy the same two-variable sentences with counting if and only if their stable vertex color classes have the same multiplicities. The comparison uses the numbers of vertices, not just the set of colors present.

## Depends on

- [Finite simple graphs](../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Vertex color refinement](../../../ComputerScience/machine-learning/supervised-learning/message-passing-gnns-and-1-wl-color-refinement.md)
- [Equivalence in finite-variable logic with or without counting](finite-variable-equivalence.md)

## Proof depends on

- [Refinement rounds and counting types](proof-components/refinement-types.md)

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §2, Theorem 2.3 (Immerman and Lander).
