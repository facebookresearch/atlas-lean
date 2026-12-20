# Antitone row labels along a path

Let $G$ be a simple graph on a finite totally ordered set $V$ and let $\pi=(v_0,\ldots,v_r)$ be a path in $G$, written as a walk with distinct vertices and $r$ edges. For an integer $d>1$, put $[d]=\{1,\ldots,d\}$ with its usual order. A row assignment $\kappa:\{0,\ldots,r\}\to[d]$ is **$\pi$-antitone** if

$$
v_s<v_t\quad\Longrightarrow\quad \kappa(s)\geq\kappa(t)
\qquad (s,t\in\{0,\ldots,r\}).
$$

The order in the premise is the order of the vertices, not the order of the positions.

## Depends on

- [Finite simple graph](../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Strict total order](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md), for the vertices and the row indices.
- [A walk in a simple graph](../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/walk-in-a-simple-graph.md)
- [The vertex list of a walk in a simple graph](../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/vertex-list-of-a-walk.md), for the positions on which the row assignment is defined.
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md), for injectivity of the position map.

## Proof depends on

None; this is a definition.

## Expansion

Separate the path comparison from its possible extension to walks with repeated vertices. Check the scope of the latter convention in a published text, in particular whether two occurrences of the same vertex may receive different rows. The comparison on p. 384 of Chaudhry and Irfan does not discuss repetitions.

## Sources

- F. Chaudhry and R. Irfan, [*On the generalized binomial edge ideals of generalized block graphs*](https://imar.ro/journals/Mathematical_Reports/Pdfs/2020/3_4/16.pdf), *Mathematical Reports* **22** (72) (2020), nos. 3–4, 381–394, §2, p. 382 for the row indices and p. 384, the implication immediately after Definition 2.1, for the weak comparison over all positions $0\le s,t\le r$.
- J. Rauh, [*Generalized binomial edge ideals*](https://arxiv.org/pdf/1210.7960v1), arXiv:1210.7960v1 (30 October 2012), §1, p. 1, for the finite index sets and row count; §2, p. 2, Definition 1, the implication defining path antitonicity and the paragraph on paths that need not be admissible. [Journal version](https://doi.org/10.1016/j.aam.2012.08.009), *Advances in Applied Mathematics* **50** (2013), no. 3, 409–414 (not read; unverified).
