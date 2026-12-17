# Admissible paths and antitone row labels

Let $G$ be a graph on a finite, totally ordered vertex set $V$. Consider a sequence $\pi=(v_0,\ldots,v_r)$ of vertices with adjacent consecutive entries. Put $x=v_0$ and $y=v_r$. Rauh calls $\pi$ **admissible** when all three conditions hold:

1. The vertices are pairwise distinct and $x<y$.
2. For $0<k<r$, either $v_k<x$ or $v_k>y$.
3. There is no path from $x$ to $y$ whose set of internal vertices is a proper subset (possibly empty) of $\{v_1,\ldots,v_{r-1}\}$.

Number the $d>1$ rows by $[d]=\{1,\ldots,d\}$. A map $\kappa:\{0,\ldots,r\}\to[d]$ is **$\pi$-antitone** when

$$
v_s<v_t\quad\Longrightarrow\quad\kappa(s)\ge\kappa(t)
\qquad(0\le s,t\le r).
$$

It is **strictly $\pi$-antitone** when it is $\pi$-antitone and $\kappa(0)>\kappa(r)$. The weak comparisons use the order of the vertices, not their order of traversal. Strictness adds only the comparison at the two endpoints.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors-and-width-parameters/graph-minors/fin-graph.md), for adjacency between consecutive vertices.
- Rauh, §2 (v1, p. 2), for the fixed total order on the vertices and the ordered row labels.

## Expansion

Keep the path indices separate from the vertex labels. On an admissible path, pairwise distinctness allows a row label at a position to be read as a label on its vertex.

## Sources

- J. Rauh, [*Generalized binomial edge ideals*](https://doi.org/10.1016/j.aam.2012.08.009), *Advances in Applied Mathematics* **50** (2013), no. 3, 409–414. Locators refer to [arXiv:1210.7960v1](https://arxiv.org/pdf/1210.7960v1): finite index sets and the row count on p. 1; vertex order, Definition 1 and the row-label conventions on p. 2.
