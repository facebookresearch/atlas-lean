# Connected nonbipartite generalized thrackles and parity embeddings

Let $G$ be a finite connected nonbipartite graph. Loops and parallel edges are allowed. The vertices cannot be partitioned into two classes with every edge joining the two classes. Then $G$ can be drawn as a generalized thrackle in the Euclidean plane if and only if it admits a parity embedding in the real projective plane $\mathbb{RP}^2$.

Cairns and Nikolayevsky draw the underlying topological graph by a smooth immersion into the Euclidean plane, with distinct vertex points and distinct tangents of incident edge ends at a vertex. Edge interiors are smooth simple curves that avoid the vertex points, and each pair of edge interiors intersects only finitely many times, all transversely. For each pair of distinct edges the number of meetings is odd. Count the transverse crossings and the common endpoint vertices, except that no common endpoint contributes when either edge is a loop.

A parity embedding is a topological embedding that sends each even circuit to a two-sided curve and each odd circuit to a one-sided curve. A circuit is a closed edge path with no repeated edges and no repeated vertices except for the return to its initial vertex; in this graph model a loop has length one and a circuit of two parallel edges has length two. Two-sided and one-sided mean, respectively, that following the circuit once preserves or reverses the local orientation of the surface.

## Depends on

- [Generalized thrackle drawing in the plane](../generalized-plane-thrackle-drawing.md), for the common odd-meeting condition on simple graphs. The smoothness, tangents and loop convention here are those of Cairns and Nikolayevsky.
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md), for the parity condition on simple graphs; the sources use local orientation and separation, respectively, to describe sidedness in the real projective plane.

## Proof depends on

- [Classification of compact surfaces](../../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md), for identifying the closed nonorientable surface of Euler characteristic one.

## Expansion

Record the oriented-closed-surface theorem (Theorem 2, with its forward and reverse directions in §§3–4). Corollary 2 is the connected nonbipartite result, not a statement about disconnected graphs or the bipartite case.

Derived here, not stated by the cited sources: detail the genus-zero specialization by viewing a finite plane drawing on the sphere and puncturing the sphere off the drawing in the other direction.

## Sources

- G. Cairns and Y. Nikolayevsky, [*Generalized Thrackle Drawings of Non-bipartite Graphs*](https://doi.org/10.1007/s00454-008-9095-5), *Discrete & Computational Geometry* 41 (2009), §1, pp. 119–120 (Definition 1 and Theorem 2, with the distinct bipartite Theorem 1 on p. 120); §2, p. 121 (drawing convention and circuits); §7, Corollary 2, p. 129.
