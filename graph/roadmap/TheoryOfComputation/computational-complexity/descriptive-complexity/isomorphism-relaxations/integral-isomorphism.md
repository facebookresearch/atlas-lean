# Integer solutions of ISO and graph isomorphism

Let $G,H$ be finite simple undirected graphs of the same positive order, with adjacency
matrices $A,B$. There is a bijection between their vertices preserving adjacency in both
directions **if and only if** $\mathrm{ISO}$ has an integer solution: a nonnegative integer
matrix $X$ with every row and column sum equal to one and $AX=XB$.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Fractional isomorphism and the system ISO](fractional-isomorphism.md)

## Proof depends on

- [Permutation Norm Characterization](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/stochastic-and-doubly-stochastic-matrices/exists-perm-eq-ite-iff-sum-abs-sub-sqrt.md): a doubly stochastic matrix with entries zero and one is a permutation matrix.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §1, equation (1) and the paragraph following it, p. 2; §4.1, equivalence immediately after the ISO display, p. 14.
