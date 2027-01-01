# Connected nonbipartite generalized thrackles and parity embeddings

Let $G$ be a finite connected nonbipartite graph. Loops and parallel edges are allowed. The vertices cannot be partitioned into two classes with every edge joining the two classes. Then $G$ can be drawn as a generalized thrackle in the Euclidean plane if and only if it admits a parity embedding in the real projective plane $\mathbb{RP}^2$.

Cairns and Nikolayevsky draw the underlying topological graph by a smooth immersion into the Euclidean plane, with distinct vertex points and distinct tangents of incident edge ends at a vertex. Edge interiors are smooth simple curves that avoid the vertex points, and each pair of edge interiors intersects only finitely many times, all transversely. For each pair of distinct edges the number of meetings is odd. Count the transverse crossings and the common endpoint vertices, except that no common endpoint contributes when either edge is a loop.

A parity embedding is a topological embedding that sends each even circuit to a two-sided curve and each odd circuit to a one-sided curve. A circuit is a closed edge path with no repeated edges and no repeated vertices except for the return to its initial vertex; in this graph model a loop has length one and a circuit of two parallel edges has length two. Two-sided and one-sided mean, respectively, that following the circuit once preserves or reverses the local orientation of the surface.

## Depends on

- [Generalized thrackle on a closed oriented surface](generalized-thrackle-on-a-closed-oriented-surface.md), for the odd-meeting convention with loops and parallel edges.
- [Parity embedding on a closed surface](parity-embedding-on-a-closed-surface.md), for the circuit and orientation conventions with loops and parallel edges.
- [Generalized thrackle drawing in the plane](../generalized-plane-thrackle-drawing.md), for the common odd-meeting condition on simple graphs.
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md), for the parity condition on simple graphs.

## Proof depends on

- [Classification of compact surfaces](../../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md), for identifying the closed nonorientable surface of Euler characteristic one.
- [Half-twisting the edge bands gives a parity embedding](half-twisted-edge-bands-parity-embedding.md), for the first step of the forward construction.
- [Mod-two self-intersection criterion](parity-embedding-self-intersection-criterion.md), for translating circuit parity into a condition on the pulled-back intersection form.
- [Rank of the updated alternating form](rank-one-update-of-alternating-form.md), for the rank comparison once the intersection forms have been identified.

## Expansion

Record the oriented-closed-surface theorem (Theorem 2, with its forward and reverse directions in §§3–4). For a connected nonbipartite graph and a connected closed oriented surface $M$, the surface on the parity-embedding side is closed and nonorientable, with Euler characteristic $\chi(M)-1$.

For the forward direction, record the comparison of intersection forms after twisting (Proposition 2 and Lemma 2), the cellular embedding rank calculation and the adjustment to the required Euler characteristic. For the converse, record untwisting (Lemma 4), the redraw with the required odd meetings (Proposition 3 and Lemmas 5–6), and the Euler-characteristic comparison and surface classification. The half-twist construction alone does not give either direction with the prescribed Euler characteristic.

Corollary 2 is the connected nonbipartite result, not a statement about disconnected graphs or the bipartite case.

Source: Cairns and Nikolayevsky state Corollary 2, for the plane, as an immediate corollary of Theorem 2 (§7, p. 129) (not read; unverified); the passage to the sphere is derived here.

## Sources

- G. Cairns and Y. Nikolayevsky, [*Generalized Thrackle Drawings of Non-bipartite Graphs*](https://doi.org/10.1007/s00454-008-9095-5), *Discrete & Computational Geometry* 41 (2009), §1, pp. 119–120 (Definition 1 and Theorem 2, with the distinct bipartite Theorem 1 on p. 120); §2, p. 121 (drawing convention and circuits); §7, Corollary 2, p. 129.
