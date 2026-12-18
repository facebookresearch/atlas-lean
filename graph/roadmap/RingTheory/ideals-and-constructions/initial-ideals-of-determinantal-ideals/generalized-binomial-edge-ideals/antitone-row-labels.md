# Antitone row labels along a walk

Let $G$ be a simple graph on a finite totally ordered set $V$ and let $\pi=(v_0,\ldots,v_r)$ be a walk in $G$ with $r\geq 0$ edges. For an integer $d>1$, put $[d]=\{1,\ldots,d\}$ with its usual order. A row assignment $\kappa:\{0,\ldots,r\}\to[d]$ is **$\pi$-antitone** if

$$
v_s<v_t\quad\Longrightarrow\quad \kappa(s)\geq\kappa(t)
\qquad (s,t\in\{0,\ldots,r\}).
$$

The comparison is between vertices, not positions. The definition does not require admissibility. Positions with the same vertex impose no comparison on each other.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Strict total order](../../../../Order/ordered-sets/strict-total-orders/strict-total-order.md), for the vertices and the row indices.
- [A walk in a simple graph](../../../../GraphTheory/paths-cycles-connectivity/walks-and-paths/walk-in-a-simple-graph.md)
- [The vertex list of a walk in a simple graph](../../../../GraphTheory/paths-cycles-connectivity/walks-and-paths/vertex-list-of-a-walk.md), for the positions on which the row assignment is defined.

## Proof depends on

None; this is a definition.

## Sources

- J. Rauh, [*Generalized binomial edge ideals*](https://arxiv.org/pdf/1210.7960v1), arXiv:1210.7960v1 (30 October 2012), §1, p. 1, for the finite index sets and row count; §2, p. 2, Definition 1, the implication defining path antitonicity and the paragraph on paths that need not be admissible. [Journal version](https://doi.org/10.1016/j.aam.2012.08.009), *Advances in Applied Mathematics* **50** (2013), no. 3, 409–414 (not read; unverified).
