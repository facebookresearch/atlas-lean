# Fractional graph isomorphism from stable vertex counts

Let $G$ and $H$ be finite nonempty simple undirected graphs. Refine their disjoint union
from a single shared vertex color. At each round the new color records the old color and
the number of neighbors of each old color. Use the same color for equal records anywhere
in the union and distinct colors for distinct records. Stop when no class splits.

The graphs are fractionally isomorphic if and only if each stable color occurs equally
often in $G$ and $H$, counting an absent color zero times.

Graphs of different orders are not fractionally isomorphic. For equal orders, write $A$
and $B$ for the respective symmetric adjacency matrices, with entry one on edges and
zero elsewhere. Fractional isomorphism means that there exists a real matrix $X$, with
rows indexed by $V(G)$ and columns by $V(H)$, satisfying

$$
X_{uv}\ge 0,\qquad \sum_{v\in V(H)}X_{uv}=1,\qquad
\sum_{u\in V(G)}X_{uv}=1,\qquad AX=XB
$$

for every row $u$ and column $v$.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Vertex color refinement](../../../../ComputerScience/machine-learning/supervised-learning/message-passing-gnns-and-1-wl-color-refinement.md)
- [Fractional isomorphism and the system ISO](fractional-isomorphism.md)

## Proof depends on

- [Stable vertex colors and counting with two variables](stable-vertex-colors-and-counting-with-two-variables.md)
- [Fractional isomorphism and two-variable counting logic](fractional-counting.md), for equal positive orders

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3:
  abstract, p. 1, attribution to Tinhofer and to Ramana, Scheinerman and Ullman (not read; unverified);
  §1, pp. 2–3, color-refinement criterion (not read; unverified);
  §4.1, pp. 14–16, Theorem 4.3 (not read; unverified).
