# Generalized thrackles and parity embeddings

A finite simple graph $G$ admits a generalized thrackle drawing in the Euclidean plane if and only if it admits a parity embedding in the real projective plane $\mathbb{RP}^2$. No connectedness or bipartiteness assumption is made.

In the drawing, vertices are distinct points and edges are simple continuous arcs joining their endpoints and passing through no other vertex. Arcs meet in finitely many points and do not touch tangentially. Each pair of distinct edges meets an odd number of times, counting both common endpoints and proper crossings. A parity embedding is crossing-free and sends every odd cycle to a one-sided simple closed curve and every even cycle to a two-sided one. Here one-sided means that deleting the curve leaves $\mathbb{RP}^2$ connected; two-sided means that it does not.

In particular, if $G$ is bipartite and admits a thrackle drawing (exactly one meeting per edge pair), it has a crossing-free embedding in the Euclidean plane.

## Depends on

- [Generalized thrackle drawing in the plane](../generalized-plane-thrackle-drawing.md).
- [Parity embedding in the projective plane](../projective-plane-parity-embedding.md).
- [Topological thrackle drawing](../topological-thrackle-drawing.md) and [graph embeddings in the two planes](../graph-embeddings-in-the-two-planes.md), for the bipartite thrackle consequence.

## Proof depends on

- [Connected nonbipartite generalized thrackles and parity embeddings](connected-nonbipartite-equivalence.md): Cairns–Nikolayevsky, Theorem 2 and its plane specialization, Corollary 2.
- [Bipartite generalized thrackles and planarity](bipartite-generalized-thrackles-and-planarity.md): Lovász–Pach–Szegedy, Theorem 1.4 (not read; unverified).
- [A generalized thrackle has no two vertex-disjoint odd cycles](generalized-thrackles-have-no-two-disjoint-odd-cycles.md): Lovász–Pach–Szegedy, Lemma 2.1(ii) for generalized thrackles, for graphs with several nonbipartite components.
- [Bipartite graphs are the graphs without odd cycles](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md).

## Expansion

Source: Fulek and Pach state Corollary 1 for all graphs (§3, p. 162) (not read; unverified) and prove it from Cairns and Nikolayevsky's Theorem 2 for nonbipartite graphs and Lovász, Pach and Szegedy's Theorem 1.4 for bipartite graphs, noting that a planar bipartite graph can be embedded in the projective plane with every cycle two-sided. A complete breakdown still needs settled sources for three steps that their proof does not spell out:

- the disconnected nonbipartite case, in both directions, beyond the bound on nonbipartite components that Lemma 2.1(ii) gives;
- the passage from a parity embedding of a bipartite graph in $\mathbb{RP}^2$ to a crossing-free embedding in the Euclidean plane;
- the comparison of the drawing conventions: smooth drawings with transverse crossings for Cairns and Nikolayevsky, Jordan arcs with no three edges through one crossing for Lovász, Pach and Szegedy, and continuous arcs without tangencies for Fulek and Pach.

Fulek–Pach explicitly note that a planar bipartite graph can be embedded in the projective plane with all cycles two-sided (not read; unverified).

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §1, pp. 160–161 (drawing convention); §2, p. 161 (parity embedding); §3, Corollary 1 and its proof, p. 162 (not read; unverified).
- G. Cairns and Y. Nikolayevsky, [*Generalized Thrackle Drawings of Non-bipartite Graphs*](https://doi.org/10.1007/s00454-008-9095-5), *Discrete & Computational Geometry* 41 (2009), Theorems 1–2, p. 120; §7, Corollary 2, p. 129; §8, p. 132 (orientation double covering as background).
- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), Theorem 1.4, p. 371, and its proof in §3, pp. 372–373; §2, Lemma 2.1(ii), p. 371, and the closing remark extending it to generalized thrackles, p. 372.
