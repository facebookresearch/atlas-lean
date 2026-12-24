# Integer solutions of ISO and graph isomorphism

Let $G,H$ be finite simple undirected graphs of the same positive order, with adjacency
matrices $A,B$. There is a bijection between their vertices preserving adjacency in both
directions **if and only if** $\mathrm{ISO}$ has an integer solution: a nonnegative integer
matrix $X$ with every row and column sum equal to one and $AX=XB$.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Fractional isomorphism and the system ISO](fractional-isomorphism.md)

## Proof depends on

- The permutation-matrix description of isomorphisms and of integral doubly stochastic matrices.

## Expansion

Identify the permutation represented by the integer matrix using the convention for
permutation matrices in §3, p. 6. Check the matrix equation against preservation of adjacency
in both directions.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §1, equation (1) and the paragraph following it, p. 2; §4.1, equivalence immediately after the ISO display, p. 14.
