# Locally finite quasi-transitive graphs avoiding the countable clique are vertex-accessible

Every locally finite quasi-transitive graph that does not contain the countable complete graph $K_\infty$ as a minor is [vertex-accessible](vertex-accessible-graph.md).

## Depends on

- [Vertex-accessible graph](vertex-accessible-graph.md)

## Proof depends on

None.
- [Ends of a graph](ends-of-a-graph.md)
- [A vertex set separates two ends](vertex-set-separates-ends.md)

## Expansion

- Define a graph to be locally finite when every vertex has finite degree (Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Section 2).
- Define an action of a group on a graph to be quasi-transitive when it has finitely many orbits on the vertices, and a graph to be quasi-transitive when it admits a quasi-transitive group action (Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Section 2).
- Define a graph $H$ to be a minor of a graph $G$ when $H$ can be obtained from $G$ by deleting vertices and edges and contracting edges, and write $K_\infty$ for the countable clique, the complete graph on $\mathbb N$ (Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Section 2).
- Define a tree-decomposition of a graph $G$ as a pair $(T,(V_t)_{t\in V(T)})$ of a tree $T$, whose vertices may have infinite degree, and subsets $V_t\subseteq V(G)$ such that the $V_t$ cover $V(G)$, $V_t\cap V_{t''}\subseteq V_{t'}$ whenever $t'$ lies on the path from $t$ to $t''$, and every edge of $G$ lies in some $G[V_t]$ (Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Section 3).
- Define the adhesion of a tree-decomposition $(T,(V_t))$ as the supremum of $|V_t\cap V_{t'}|$ over the edges $tt'$ of $T$ (Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Section 3).
- Define a tree-decomposition $(T,(V_t))$ of $G$ to be canonical when $\mathrm{Aut}(G)$ acts on $T$ by automorphisms with $V_t\cdot\gamma=V_{t\cdot\gamma}$ for every $\gamma\in\mathrm{Aut}(G)$ and $t\in V(T)$ (Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Section 3).
- Define the torso of a tree-decomposition $(T,(V_t))$ at $t$ as the graph on $V_t$ whose edges are those of $G[V_t]$ together with every pair of vertices lying in a common set $V_t\cap V_{t'}$ with $tt'\in E(T)$ (Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Section 3).
- Define the width of a tree-decomposition $(T,(V_t))$ as $\sup_t(|V_t|-1)$ and the treewidth of a graph as the infimum of the widths of its tree-decompositions (Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Section 3).
- Define the degree of an [end](ends-of-a-graph.md) $\omega$ as the supremum, in $\mathbb N\cup\lbrace\infty\rbrace$, of the numbers of pairwise disjoint rays belonging to $\omega$ (Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Section 2).
- Prove that every locally finite graph $G$ avoiding $K_\infty$ as a minor, with a group acting quasi-transitively on it, has a canonical tree-decomposition of adhesion at most $3$ whose torsos are quasi-transitive minors of $G$ and whose non-planar torsos have bounded treewidth (Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Theorem 4.3).
- Prove that every locally finite quasi-transitive planar graph is vertex-accessible (used without proof in Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Section 5.2, proof of Theorem 5.2, citing Dunwoody, *Planar graphs and covers*, 2007, Theorem 3.8).
- Prove that for a connected locally finite quasi-transitive graph of bounded treewidth there is an integer $k$ such that every end has degree at most $k$ (used without proof in Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Theorem 3.5, citing Hamann, Lehner, Miraftab and Rühmann, *A Stallings type theorem for quasi-transitive graphs*, 2022, Theorem 7.5).
- Prove that an end of finite degree $k$ is [separated](vertex-set-separates-ends.md) from every other end by a set of at most $k$ vertices (stated without proof in Esperet, Giocanti and Legrand-Duchesne, 2024, arXiv:2304.01823v4, Section 2).

## Sources

- L. Esperet, U. Giocanti and C. Legrand-Duchesne, "The structure of quasi-transitive graphs avoiding a minor with applications to the domino problem", Journal of Combinatorial Theory, Series B 169 (2024), 561–613, https://doi.org/10.1016/j.jctb.2024.08.002; arXiv:2304.01823v4, Section 5.2, Theorem 5.2 and its proof.
- Esperet, Giocanti and Legrand-Duchesne, arXiv:2304.01823v4 (2024), read; published as the work cited above.
