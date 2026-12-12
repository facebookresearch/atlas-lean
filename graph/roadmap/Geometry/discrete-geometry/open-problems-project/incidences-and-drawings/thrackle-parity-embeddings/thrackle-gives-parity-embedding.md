# From a generalized thrackle to a parity embedding

Let $G$ be a finite connected non-bipartite graph and $M$ an oriented closed surface. If $G$ can be drawn as a generalized thrackle on $M$, then $G$ admits a parity embedding in a non-orientable closed surface $N$ with $\chi(N) = \chi(M) - 1$.

A *closed surface* is a compact connected 2-manifold without boundary; it is *orientable* when it admits a consistent choice of local orientation, and *non-orientable* otherwise, and $\chi$ denotes its Euler characteristic. A *generalized thrackle drawing* of a finite graph $G$ on a closed surface $M$ draws the vertices as distinct points and each edge as a smooth simple arc between the points of its ends, with distinct tangents at a vertex, with edge interiors avoiding the vertex points, and with each pair of edge interiors meeting in finitely many points, all transverse; the requirement is that each pair of distinct edges meet an odd number of times, counting transverse crossings and common endpoints, except that a common endpoint is not counted when either edge is a loop. A *circuit* is a closed edge path with no repeated edges and no repeated vertices other than the return to its start, so a loop is a circuit of length one and a pair of parallel edges is a circuit of length two; a circuit is *even* or *odd* according to the parity of its length. A *parity embedding* of $G$ in a closed surface $N$ is a topological embedding that carries every even circuit to a two-sided curve and every odd circuit to a one-sided curve, where two-sided and one-sided mean that travelling once around the curve preserves, respectively reverses, the local orientation of $N$.

## Depends on

- [Generalized thrackle drawing in the plane](../generalized-plane-thrackle-drawing.md), the same odd-meeting condition in the planar case.
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md), the same parity condition in the projective-plane case.

## Proof depends on

The proof is not broken down here.

## Expansion

Record the argument of §3, pp. 123–126, in its own pages: the length homomorphism $l$ on first homology with $\mathbb{Z}_2$ coefficients; the alternating form $\omega_E$ attached to an embedding and the form $\omega_T$ attached to a drawing; the criterion of Lemma 1, p. 122, for an embedding of a connected graph in a closed surface to be a parity embedding; the identity $\omega_E = \omega_T + l \otimes l$ of Lemma 2, p. 123; and the rank comparison of Lemma 3, p. 124, which is what yields $\chi(N) \ge \chi(M) - 1$ and so the surface of the statement. Each page should define the forms it uses on that page rather than refer forward.

## Sources

- G. Cairns and Y. Nikolayevsky, [*Generalized Thrackle Drawings of Non-bipartite Graphs*](https://doi.org/10.1007/s00454-008-9095-5), *Discrete & Computational Geometry* 41 (2009), 119–134: the forward direction of Theorem 2, proved in §3, pp. 123–126, with Lemma 1 on p. 122. (Read in the published version.)
