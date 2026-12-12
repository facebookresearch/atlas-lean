# Bipartite generalized thrackles and planarity

A finite bipartite graph $G$ without loops or multiple edges can be drawn as a generalized thrackle in the Euclidean plane if and only if $G$ is planar, that is, it has a crossing-free embedding in the Euclidean plane.

Lovász, Pach and Szegedy draw a graph by representing its vertices by distinct points and each edge by a Jordan arc joining the points of its endpoints and passing through no other vertex. They assume that no three edges cross at the same point. A crossing is a common interior point of two edges, and it is proper when, in a small neighborhood of it, one edge passes from one side of the other edge to the other side. Two edges meet at a common endpoint or at a proper crossing, and only these meetings are counted. A drawing is a generalized thrackle when every two distinct edges meet an odd number of times.

## Depends on

- [Graph embeddings in the plane and projective plane](../graph-embeddings-in-the-two-planes.md), for planarity.
- [Plane arc](../../../../../GraphTheory/not-yet-classified/hill-conjecture-for-complete-graph-crossing-numb/plane-arc.md), for the arcs representing edges.

## Proof depends on

- Kuratowski's theorem: a finite graph is planar if and only if it contains no subdivision of $K_5$ or $K_{3,3}$.
- Lovász, Pach and Szegedy's Lemmas 2.2 and 2.3 for generalized thrackles: two cycles with exactly one common vertex $v$ cross in a small neighborhood of $v$ if and only if both are odd, and a $\Theta$-subgraph is a converter if and only if at most one of its three paths has odd length.
- The construction of a generalized thrackle drawing from a crossing-free embedding of a bipartite planar graph.

## Expansion

Record Kuratowski's theorem and Lemmas 2.2 and 2.3, which the source proves for thrackles and extends to generalized thrackles in the remark closing its §2. Its §3 proves that a thrackleable bipartite graph contains no subdivision of $K_5$ or $K_{3,3}$ (Theorem 1.2), and the proof of Theorem 1.4 observes that the same argument applies to generalized thrackles. For the converse, the proof of Theorem 1.4 starts from a crossing-free embedding with the two vertex classes in the half-planes $y > 0$ and $y < -1$ and every edge vertical in the strip $-1 \le y \le 0$, reflects the upper half-plane about the $y$-axis, reconnects the edges by segments across the strip, and reverses the circular order of the edges at each vertex.

## Sources

- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376: §1 (drawing convention, generalized thrackles and Theorem 1.4, p. 371); §2, Lemmas 2.2–2.3 and the closing remark, pp. 371–372; §3, proofs of Theorems 1.2 and 1.4, pp. 372–373.
