# Bipartite generalized thrackles and plane embeddings

A bipartite graph can be drawn as a generalized thrackle if and only if it is planar. Here the graph $G$ is finite and simple, and bipartite means that its vertices can be partitioned into two classes such that each edge joins different classes. No connectedness assumption is made. Planarity means that $G$ has a crossing-free embedding in the Euclidean plane.

In the Euclidean plane, Lovász, Pach, and Szegedy draw vertices at distinct points and edges as Jordan arcs joining the corresponding endpoints and passing through no other vertex. They assume that no three edges have a common interior crossing. A generalized thrackle requires each pair of distinct edges to meet an odd number of times, counting as meetings a common endpoint and proper crossings. At a proper crossing one arc passes from one side of the other arc to the other side. Crossings of incident edges count too.

## Depends on

- [Generalized thrackle drawing in the plane](../generalized-plane-thrackle-drawing.md), for the same endpoint and proper-crossing counts. Lovász–Pach–Szegedy's drawing convention includes the no-three-edges assumption above.
- [Graph embeddings in the two planes](../graph-embeddings-in-the-two-planes.md): this theorem uses the Euclidean-plane case, not a projective-plane embedding.

## Proof depends on

The forward implication in §3 uses Kuratowski's theorem and the generalized-thrackle forms of Lemmas 2.2 and 2.3. The reverse implication uses a construction from a crossing-free plane drawing.

## Expansion

Record the subdivision exclusions in the Kuratowski argument, retaining the no-three-edges convention in the applications of Lemmas 2.2 and 2.3. For the converse, isolate the strip placement, reflection and reconnection, and reversal of the cyclic order of incident arcs near vertices in the proof of Theorem 1.4.

## Sources

- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), §1, pp. 369–371 (drawing conventions, definition, and Theorem 1.4 on p. 371); §2, Lemmas 2.2–2.3 and closing remark, pp. 371–372; §3, proofs of Theorem 1.2 (p. 372) and Theorem 1.4 (p. 373).
