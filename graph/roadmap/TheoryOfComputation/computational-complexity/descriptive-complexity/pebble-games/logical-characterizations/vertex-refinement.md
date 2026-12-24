# Two-variable counting logic and vertex refinement

For two finite nonempty simple undirected graphs, compare agreement on two-variable counting
sentences with equality of the multiplicities of every stable vertex color. Start from a
single color and refine the two graphs together by neighbor counts.

## Depends on

- [Finite simple graphs](../../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Equivalence in $k$-variable counting logic](../counting-equivalence.md)
- [Vertex color refinement](../../../../../ComputerScience/machine-learning/supervised-learning/message-passing-gnns-and-1-wl-color-refinement.md)

## Proof depends on

- An independent source for the correspondence between the two-variable fragment and stable vertex colors.

## Expansion

Source both directions of Theorem 2.3 with the same initial color on both graphs. Specify
how the two multiplicities of a color are compared, including when that color occurs in
only one graph.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  §2, p. 5, vertex color refinement and Theorem 2.3.
