# Generalized thrackle drawings in the plane and on the sphere

A finite graph $G$ can be drawn as a generalized thrackle in the Euclidean plane if and only if it can be drawn as a generalized thrackle on the sphere $S^2$. The sphere carries its usual smooth structure and is an oriented closed surface with $\chi(S^2) = 2$.

A *closed surface* is a compact connected 2-manifold without boundary; it is *orientable* when it admits a consistent choice of local orientation, and *non-orientable* otherwise, and $\chi$ denotes its Euler characteristic. A *generalized thrackle drawing* of a finite graph $G$ on a closed surface $M$ draws the vertices as distinct points and each edge as a smooth simple arc between the points of its ends, with distinct tangents at a vertex, with edge interiors avoiding the vertex points, and with each pair of edge interiors meeting in finitely many points, all transverse; the requirement is that each pair of distinct edges meet an odd number of times, counting transverse crossings and common endpoints, except that a common endpoint is not counted when either edge is a loop. A *circuit* is a closed edge path with no repeated edges and no repeated vertices other than the return to its start, so a loop is a circuit of length one and a pair of parallel edges is a circuit of length two; a circuit is *even* or *odd* according to the parity of its length. A *parity embedding* of $G$ in a closed surface $N$ is a topological embedding that carries every even circuit to a two-sided curve and every odd circuit to a one-sided curve, where two-sided and one-sided mean that travelling once around the curve preserves, respectively reverses, the local orientation of $N$.

## Depends on

- [Generalized thrackle drawing in the plane](../generalized-plane-thrackle-drawing.md), the planar case of the drawing convention.

## Proof depends on

The proof is not broken down here.

## Expansion

Both directions are transfers along stereographic projection, and each needs its own page. From the plane to the sphere: a drawing is compact, so its image misses no more than a bounded part of the plane, and stereographic projection carries it to a drawing on $S^2$ missing the point at infinity, preserving tangents at vertices, transversality, and the number of meetings of each pair of edges. From the sphere to the plane: a drawing on $S^2$ meets only finitely many arcs, so some point of $S^2$ lies on no vertex and no edge, and projecting from that point gives a drawing in the plane with the same meeting numbers. The parity condition is preserved because the count of meetings of each pair of distinct edges is unchanged.

## Sources

- G. Cairns and Y. Nikolayevsky, [*Generalized Thrackle Drawings of Non-bipartite Graphs*](https://doi.org/10.1007/s00454-008-9095-5), *Discrete & Computational Geometry* 41 (2009), 119–134: §7, p. 129, states Corollary 2 for the plane as an immediate corollary of Theorem 2, which is about closed surfaces; the passage between the plane and the sphere is the step that comparison leaves implicit, and it is recorded here rather than attributed to the source. (Read in the published version.)
