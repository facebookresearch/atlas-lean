# Vertex color refinement and fractional isomorphism

Let $G,H$ be finite nonempty simple undirected graphs. Run vertex color refinement on disjoint
copies with a single shared initial color. In each round split the current colors by the
numbers of neighbors in each old color, using the same color names on both graphs. Stop when
no class splits.

The graphs are fractionally isomorphic if and only if every final color occurs on equally
many vertices of $G$ and of $H$.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Vertex color refinement](../../../../ComputerScience/machine-learning/supervised-learning/message-passing-gnns-and-1-wl-color-refinement.md)
- [Fractional isomorphism and the system ISO](fractional-isomorphism.md)

## Proof depends on

- [Fractional isomorphism and two-variable counting logic](fractional-counting.md)
- [Two-variable counting logic and vertex refinement](../pebble-games/logical-characterizations/vertex-refinement.md)

## Expansion

Source the vertex-color characterization of $C^2$ separately, using the uniform start and
the stable color multiplicities, and account for unequal orders before using the equal-order result.

## Related topics

- [All-round color agreement and common equitable colorings](../../../../ComputerScience/machine-learning/graph-neural-network-verification/wl-colors-forall-eq-iff-exists-is-common.md)

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  abstract, p. 1 (attribution to Tinhofer and to Ramana, Scheinerman and Ullman);
  §1, pp. 2–3, color-refinement criterion; §2, p. 5, stable coloring and Theorem 2.3;
  §4.1, pp. 14–16, Theorem 4.3.
