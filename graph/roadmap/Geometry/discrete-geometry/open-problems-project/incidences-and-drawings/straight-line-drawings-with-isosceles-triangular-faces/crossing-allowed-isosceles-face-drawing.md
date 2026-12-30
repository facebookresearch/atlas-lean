# Crossing-allowed isosceles-face drawing

The input is a finite graph $G$ with a fixed crossing-free embedding $D$ in $\mathbb R^2$. The boundary of each bounded face of $D$ must be a cycle of three edges. For each such cycle, record the unordered triple $\{u,v,w\}$ of its vertices. The set $\mathcal T_D$ of these triples is fixed before choosing the new vertex positions.

A *crossing-allowed isosceles-face drawing* of this input places the vertices at distinct points $p_v$ of $\mathbb R^2$ and draws every edge $uv$ as the segment joining $p_u$ and $p_v$. For each $\{u,v,w\}\in\mathcal T_D$, the three image points must be noncollinear and at least two of their three pairwise distances must be equal. In particular an equilateral triangle is allowed. If $\mathcal T_D$ is empty, there is no triangle condition.

The segments of the new drawing may cross. A crossing is not a new vertex of $G$, and the regions of the new drawing do not supply additional triples to test.

## Depends on

- [Graph embeddings in the plane](../graph-embeddings-in-the-two-planes.md) and their [faces](../face-size-in-a-graph-embedding.md), the connected components of the complement of the embedded graph.
- [Closed segments in the plane](../../../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/segment.md).
- Euclidean distance in $\mathbb R^2$ and [noncollinearity](../../../part-01/convex-and-general-position-of-point-sets/non-trilinear.md) on each prescribed triple separately.

## Sources

- [The Open Problems Project, problem 69](https://topp.openproblem.net/p69), Statement, for the bounded-face condition and the distinction between allowing crossings and requiring a plane drawing.
- János Pach, [*The Beginnings of Geometric Graph Theory*](https://cs.nyu.edu/~pach/publications/beginnings020713.pdf), §1, for drawing graphs by possibly intersecting straight-line edges.
