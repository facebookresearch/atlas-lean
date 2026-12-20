# Fractional isomorphism and the system ISO

Take two finite simple undirected graphs $G,H$ of the same positive order $n$, with adjacency
matrices $A,B$. Each entry is $1$ on an edge and $0$ otherwise, in particular $0$ on the
diagonal. The system $\mathrm{ISO}$ asks for a matrix $X$ with rows indexed by $G$ and
columns by $H$ such that

$$
 X_{ab}\ge 0,\qquad \sum_{b'} X_{ab'}=1,\qquad \sum_{a'} X_{a'b}=1,\qquad AX=XB.
$$

The entry and sum conditions hold for every vertex $a$ of $G$ and $b$ of $H$; each sum runs
over the corresponding whole vertex set. The graphs are **fractionally isomorphic** when
$\mathrm{ISO}$ has a real solution. Graphs of different orders are not fractionally isomorphic.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Adjacency matrices](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/adjacency-matrix/adjacency-matrix.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §4.1, p. 14, display ISO, Definition 4.1 and the order condition following it; §1, equation (1), p. 2.
