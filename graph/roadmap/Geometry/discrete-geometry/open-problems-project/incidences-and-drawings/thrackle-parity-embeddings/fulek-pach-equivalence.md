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
- [Bipartite generalized thrackles and plane embeddings](bipartite-planar-equivalence.md): Lovász–Pach–Szegedy, Theorem 1.4.
- [Bipartite graphs are the graphs without odd cycles](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md), for the component and surface passages below.

## Expansion

Derived here, not stated by the cited sources: justify the passage between drawing conventions. For the application of Cairns–Nikolayevsky, account for smoothing and the crossing and endpoint tangent conditions; for Lovász–Pach–Szegedy, separate simultaneous interior crossings without changing the meeting counts modulo two. On the embedding side, identify the local orientation test with the separation test for simple closed curves in $\mathbb{RP}^2$.

Derived here, not stated by the cited sources: handle disconnected nonbipartite graphs in both directions. For a plane generalized thrackle, use the generalized form of Lovász–Pach–Szegedy's Lemma 2.1(ii) to rule out two nonbipartite components. Apply the connected case to the nonbipartite component, and fit the plane embeddings of the other components into disjoint discs in its complement. In the reverse direction, justify joining components of the parity embedding by crossing-free bridges, which add no cycles, then restricting the connected graph's generalized thrackle drawing to the original graph. Do not combine separate generalized thrackle drawings merely by placing them in disjoint discs: edges in different components must meet oddly too.

Fulek–Pach explicitly note that a planar bipartite graph can be embedded in the projective plane with all cycles two-sided.

Derived here, not stated by the cited sources: give the passage from the plane by placing its embedding in an open disc. For the reverse passage in the bipartite case, justify lifting the parity embedding component by component to the sphere, the orientation double cover of $\mathbb{RP}^2$. Use the trivial sheet permutation around the even fundamental cycles of a spanning forest to lift each component homeomorphically, then obtain plane embeddings. This passage requires the parity condition, not merely an embedding in $\mathbb{RP}^2$.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §1, pp. 160–161 (drawing convention); §2, p. 161 (parity embedding); §3, Corollary 1 and its proof, p. 162.
- G. Cairns and Y. Nikolayevsky, [*Generalized Thrackle Drawings of Non-bipartite Graphs*](https://doi.org/10.1007/s00454-008-9095-5), *Discrete & Computational Geometry* 41 (2009), Theorems 1–2, p. 120; §7, Corollary 2, p. 129; §8, p. 132 (orientation double covering as background).
- L. Lovász, J. Pach, and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), Theorem 1.4, p. 371, and its proof in §3, pp. 372–373; §2, Lemma 2.1(ii), p. 371, and the closing remark extending it to generalized thrackles, p. 372.
