# Conway's doubling of an odd cycle in a thrackle

Let $G$ be a finite simple graph drawn in the plane with distinct vertex points and a simple arc for each edge, joining its endpoints and passing through no other vertex. Incident edges meet only at their common endpoint, and nonincident edges meet exactly once, in a proper crossing. Let $C$ be a cycle of odd length $k$ in this drawing.

Conway's doubling replaces each vertex $v$ of $C$ by two nearby vertices $v_1,v_2$. In place of each edge $vw$ of $C$, it draws arcs near that edge joining $v_1$ to $w_2$ and $v_2$ to $w_1$. At $v$, the two initial arcs of $C$ divide the local cyclic order into two sectors. The other edge arcs leaving $v$ are reattached to $v_1$ or $v_2$ according to their sector, in the local arrangement of Figure 3 of the thesis: each arc from one sector crosses each arc from the other sector exactly once near $v$. Edges not incident to any vertex of $C$ are unchanged.

The doubled drawing is a thrackle, with the same exactly-once condition. Its graph is bipartite, meaning the vertices split into two parts with every edge joining different parts. The copies of the edges of $C$ form a single cycle of length $2k$.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md).

## Proof depends on

- [Bipartite graphs are the graphs without odd cycles](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md).

## Expansion

Retain the cyclic order of the incident arcs used in Figure 3, not just the abstract replacement of vertices and edges. For the drawing conclusion, record the proper crossings inherited from the original drawing and verify the local crossings at split vertices. The parity argument for bipartiteness does not verify that two edges meet exactly once.

Record the plane intersection-parity prerequisites of Cairns and Nikolayevsky's Lemmas 1 and 2, including how the local cyclic order determines the contribution at common vertices and along common paths.

## Sources

- R. Fulek, [*Intersection Patterns of Edges in Topological Graphs*](https://doi.org/10.5075/epfl-thesis-5334), EPFL thesis 5334 (2012), §2, p. 8 (graph, drawing and bipartite conventions); §3, p. 11 (thrackle condition); §3.1, pp. 14–15, Lemma 3.5 and Figure 3.
- G. Cairns and Y. Nikolayevsky, [*Bounds for Generalized Thrackles*](https://doi.org/10.1007/s004549910013), *Discrete & Computational Geometry* 23 (2000), 191–206, introduction, p. 191 (exactly-once condition), and §1, Definition 1, Lemmas 1–2 and Figure 2, pp. 193–195. Their construction preserves thrackles, and the hypothesis of Lemma 2 holds in the plane.
- R. Fulek and J. Pach, [*A computational approach to Conway’s thrackle conjecture* (authors' copy associated with the GD 2010 proceedings)](https://users.renyi.hu/~pach/publications/thrackleLNCS0080910.pdf), §2, Lemma 5 and Figure 3(b), p. 4 of that copy.
