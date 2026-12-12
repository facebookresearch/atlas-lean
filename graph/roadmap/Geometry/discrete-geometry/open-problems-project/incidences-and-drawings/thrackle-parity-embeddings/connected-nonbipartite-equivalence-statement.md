# Connected nonbipartite generalized thrackles and parity embeddings

Let $G$ be a finite connected nonbipartite graph. Loops and parallel edges are allowed. The vertices cannot be partitioned into two classes with every edge joining the two classes. Then $G$ can be drawn as a generalized thrackle in the Euclidean plane if and only if it admits a parity embedding in the real projective plane $\mathbb{RP}^2$.

A *closed surface* is a compact connected 2-manifold without boundary; it is *orientable* when it admits a consistent choice of local orientation, and *non-orientable* otherwise, and $\chi$ denotes its Euler characteristic. A *generalized thrackle drawing* of a finite graph $G$ on a closed surface $M$ draws the vertices as distinct points and each edge as a smooth simple arc between the points of its ends, with distinct tangents at a vertex, with edge interiors avoiding the vertex points, and with each pair of edge interiors meeting in finitely many points, all transverse; the requirement is that each pair of distinct edges meet an odd number of times, counting transverse crossings and common endpoints, except that a common endpoint is not counted when either edge is a loop. A *circuit* is a closed edge path with no repeated edges and no repeated vertices other than the return to its start, so a loop is a circuit of length one and a pair of parallel edges is a circuit of length two; a circuit is *even* or *odd* according to the parity of its length. A *parity embedding* of $G$ in a closed surface $N$ is a topological embedding that carries every even circuit to a two-sided curve and every odd circuit to a one-sided curve, where two-sided and one-sided mean that travelling once around the curve preserves, respectively reverses, the local orientation of $N$.

## Depends on

- [Generalized thrackle drawing in the plane](../generalized-plane-thrackle-drawing.md), for the common odd-meeting condition on simple graphs.
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md), for the parity condition on simple graphs.

## Proof depends on

- [Generalized thrackles on an oriented closed surface](oriented-surface-equivalence.md), applied with $M = S^2$, where $\chi(M) = 2$, so that the surface it produces is non-orientable with Euler characteristic one.
- [Generalized thrackle drawings in the plane and on the sphere](plane-and-sphere-thrackle-drawings.md), which moves the drawing between the plane and $S^2$.
- [Classification of compact surfaces](../../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md), which identifies the non-orientable closed surface of Euler characteristic one as $\mathbb{RP}^2$.

## Sources

- G. Cairns and Y. Nikolayevsky, [*Generalized Thrackle Drawings of Non-bipartite Graphs*](https://doi.org/10.1007/s00454-008-9095-5), *Discrete & Computational Geometry* 41 (2009), 119–134: Corollary 2, §7, p. 129, stated there as an immediate corollary of Theorem 2; Definition 1 and Theorem 2 in §1, p. 120, with the distinct bipartite Theorem 1 on p. 120; the drawing convention and circuits in §2, p. 121. (Read in the published version.)
