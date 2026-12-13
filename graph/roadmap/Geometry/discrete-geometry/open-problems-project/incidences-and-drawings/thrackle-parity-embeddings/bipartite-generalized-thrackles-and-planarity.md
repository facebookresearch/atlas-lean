# Bipartite generalized thrackles and planarity

A finite bipartite graph $G$ without loops or multiple edges can be drawn as a generalized thrackle in the Euclidean plane if and only if $G$ is planar, that is, it has a crossing-free embedding in the Euclidean plane.

Lovász, Pach and Szegedy draw a graph by representing its vertices by distinct points and each edge by a Jordan arc joining the points of its endpoints and passing through no other vertex. They assume that no three edges cross at the same point. Any two edges have only finitely many points in common, an assumption the source leaves tacit; Fulek and Pach state it explicitly for topological graphs. A crossing is a common interior point of two edges, and it is proper when, in a small neighborhood of it, one edge passes from one side of the other edge to the other side. Two edges meet at a common endpoint or at a proper crossing, and only these meetings are counted. A drawing is a generalized thrackle when every two distinct edges meet an odd number of times.

## Depends on

- [Graph embeddings in the plane and projective plane](../graph-embeddings-in-the-two-planes.md), for planarity.
- [Plane arc](../../../../../GraphTheory/not-yet-classified/hill-conjecture-for-complete-graph-crossing-numb/plane-arc.md), for the arcs representing edges.

## Proof depends on

- Kuratowski's theorem: a finite graph is planar if and only if it contains no subdivision of $K_5$ or $K_{3,3}$.
- Lovász, Pach and Szegedy's Lemmas 2.2 and 2.3 for generalized thrackles. Lemma 2.2: two cycles with exactly one common vertex $v$ cross in a small neighborhood of $v$ if and only if both are odd. Lemma 2.3: a $\Theta$-subgraph, made of three internally disjoint paths between two vertices $u$ and $v$, is a converter if and only if at most one of its three paths has odd length; it is a preserver when the initial pieces of the three paths at $u$ follow each other in the same circular order (clockwise or counterclockwise) as their final pieces around $v$, and a converter otherwise.
- For the converse: a crossing-free embedding of a bipartite planar graph with the two vertex classes $V_1$, $V_2$ in the half-planes $y > 0$ and $y < -1$, in which every edge joins a vertex of $V_1$ to a vertex of $V_2$ and each piece of an edge in the strip $-1 \le y \le 0$ is a vertical segment. The source starts from such an embedding without proving that one exists.
- The construction of a generalized thrackle drawing from such an embedding. The source does not spell out why the reconnected edges are Jordan arcs when an edge has several pieces in the strip.

## Expansion

Record Kuratowski's theorem; Lemma 2.2, which the source proves for thrackles, and Lemma 2.3, whose proof it describes as very similar, both extended to generalized thrackles by the remark closing its §2; and the embedding used for the converse. Its §3 proves Theorem 1.2, that every thrackleable bipartite graph is planar, by excluding subdivisions of $K_5$ and $K_{3,3}$, and the proof of Theorem 1.4 observes that the same argument applies to generalized thrackles. For the converse, the proof of Theorem 1.4 starts from that embedding, erases its part in the strip $-1 \le y \le 0$, reflects the upper half-plane about the $y$-axis, reconnects the edges by segments across the strip, and reverses the circular order of the edges at each vertex.

## Sources

- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), 369–376: §1 (drawing convention, generalized thrackles, Theorems 1.2 and 1.4); §2 (Lemmas 2.2–2.3, the definition of preservers and converters, and the closing remark); §3 (proofs of Theorems 1.2 and 1.4). In the [authors' copy](https://lovasz.web.elte.hu/morepapers/thrackle.pdf) these are on pp. 1–3, 4 and 5–6.
- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §1, condition (ii) of the definition of a topological graph, that two arcs meet in finitely many points ([authors' version, arXiv:1708.08037v1](https://arxiv.org/pdf/1708.08037v1), §1).
