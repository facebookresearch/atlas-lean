# Conway's odd-cycle doubling gives a bipartite graph

Let $G$ be a finite simple graph drawn in the plane with distinct vertex points and a simple arc for each edge, joining its endpoints and passing through no other vertex. Incident edges meet only at their common endpoint, and nonincident edges meet exactly once, in a proper crossing. Let $C$ be a cycle of odd length $k$ in this drawing.

Orient $C$. Conway's doubling replaces each vertex $v$ of $C$ by two nearby vertices $v_1,v_2$. In place of each edge $vw$ of $C$, it draws arcs near that edge joining $v_1$ to $w_2$ and $v_2$ to $w_1$. At each $v$, the oriented cycle determines a left sector and a right sector between its two initial arcs in the local cyclic order. Reattach the other edges of $G$ at $v$ whose initial arcs lie in the left sector to $v_1$, and those in the right sector to $v_2$, using that same side assignment at every vertex. The local arrangement in Figure 3 of the thesis makes each arc from one sector cross each arc from the other sector exactly once near $v$. Edges not incident to any vertex of $C$ are unchanged.

The resulting graph is bipartite: its vertices split into two parts with every edge joining different parts. The copies of the edges of $C$ form a single cycle of length $2k$.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md).

## Proof depends on

- [Bipartite graphs are the graphs without odd cycles](../../../../../GraphTheory/social-networks/balance-of-signed-graphs/is-bipartite-iff-forall-is-cycle-even.md).

## Expansion

Retain the cyclic order of the incident arcs used in Figure 3, not just the abstract replacement of vertices and edges. Record the plane intersection-parity prerequisites of Cairns and Nikolayevsky's Lemmas 1 and 2, including how the local cyclic order determines the contribution at common vertices and along common paths.

Derived here, not stated by the cited sources: to verify the separate drawing claim below, account for proper crossings inherited from the original drawing and the local crossings at the split vertices. The parity argument for bipartiteness does not establish that each pair of edges meets exactly once.

## Remarks

The source's claims beyond the statement above. Fulek (p. 14): “It is easy to verify that G′ is drawn as a thrackle, which is stated as part (ii) of the following lemma (see also Lemma 2 in [10]).” Cairns and Nikolayevsky (p. 194): “If the original cycle is odd, one ends up with a thrackled even cycle which is twice as long, and if it is even, one obtains a pair of disjoint even cycles of the same length which still form a (disconnected) thrackle. This procedure can be carried out not only for a separate cycle, but also for a cycle within a thrackled graph, or within a generalized thrackle, and the procedure can be made on any surface (see Fig. 2).” Neither source supplies a proof that the doubled drawing is a thrackle.

## Sources

- R. Fulek, [*Intersection Patterns of Edges in Topological Graphs*](https://doi.org/10.5075/epfl-thesis-5334), EPFL thesis 5334 (2012), §2, p. 8 (graph, drawing and bipartite conventions); §3, p. 11 (thrackle condition); §3.1, pp. 14–15, the construction, Figure 3, and Lemma 3.5(i) and its proof.
- G. Cairns and Y. Nikolayevsky, [*Bounds for Generalized Thrackles*](https://doi.org/10.1007/s004549910013), *Discrete & Computational Geometry* 23 (2000), 191–206, introduction, p. 191 (exactly-once condition), and §1, Definition 1 and Lemma 1, pp. 193–194, and Figure 2 and Lemma 2, p. 194. The remark on p. 195 states that the hypothesis of Lemma 2 holds in the plane.
- R. Fulek and J. Pach, [*A computational approach to Conway’s thrackle conjecture* (authors' copy associated with the GD 2010 proceedings)](https://users.renyi.hu/~pach/publications/thrackleLNCS0080910.pdf), §2, Lemma 5(i) and Figure 3(b), p. 4 of that copy.
