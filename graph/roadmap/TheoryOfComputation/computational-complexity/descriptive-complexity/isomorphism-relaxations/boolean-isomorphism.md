# Boolean isomorphism and the system B-ISO

Let $G,H$ be finite simple undirected graphs with positive orders $m,n$ and adjacency
matrices $A,B$. Let $A^c,B^c$ be the adjacency matrices of the complements: switch zeros
and ones off the diagonal and keep the diagonal zero.

The graphs are **Boolean isomorphic** if there is an $m\times n$ matrix $X$ of zeros and ones
with at least one $1$ in every row and every column, satisfying

$$
 AX=XB,\qquad A^cX=XB^c.
$$

This is $\mathrm{B\text{-}ISO}$. Use disjunction for addition and conjunction for multiplication.
The orders $m,n$ need not coincide.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Adjacency matrices](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/adjacency-matrix/adjacency-matrix.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §3.1, p. 10, Boolean arithmetic; §4.2, pp. 16–17, complements, Definition 4.5 and display B-ISO.
