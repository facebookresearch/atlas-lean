# A tree is a decomposable graph whose maximal cliques are its edges

Let $T = (V, E)$ be a [tree](../../../GraphTheory/paths-cycles-connectivity/trees/tree.md) on $V = \{1, \dots, d\}$ with $d \ge 2$, its edges read as two-element sets of vertices, and write $\deg(i)$ for the number of edges of $T$ at a vertex $i$. In a graph, a set $S$ of vertices separates a set $U$ of vertices from a set $W$ if every path in the graph from a vertex of $U$ to a vertex of $W$ meets $S$. A graph is called decomposable when it is complete, or when its vertex set splits into disjoint sets $V_1$, $S$, $V_2$ with $V_1$ and $V_2$ nonempty, $S$ complete and separating $V_1$ from $V_2$, and the subgraphs induced on $V_1 \cup S$ and on $S \cup V_2$ decomposable.

**Theorem.**

1. $T$ is decomposable.
2. The maximal cliques of $T$ are its $d - 1$ edges.
3. The edges of $T$ can be listed as $C_1, \dots, C_{d-1}$ so that, for each $j \ge 2$, the set $D_j = C_j \cap (C_1 \cup \dots \cup C_{j-1})$ consists of a single vertex. In every such listing, $D_j \subseteq C_i$ for some $i \lt j$, and each vertex $i$ is the vertex of $D_j$ for exactly $\deg(i) - 1$ indices $j$.

## Expansion

The result is derived here; its proof is in the description of the change that added this page. A good expansion adds pages for the existence of a leaf in a finite tree with at least two vertices, the decomposition of a tree at a leaf into that leaf's edge and the graph left by deleting the leaf, which is again a tree, the maximal cliques of a graph without triangles, and the listings of the edges of a tree in which each edge after the first shares exactly one vertex with the earlier ones.

## Depends on

- [Tree (undirected simple graph)](../../../GraphTheory/paths-cycles-connectivity/trees/tree.md)

## Proof depends on

- [Edges plus components of a forest](../../../ComputerScience/greedy-algorithms-and-matroids/graphic-matroid/ncard-edge-set-add-card-connected-compon.md): for the $d - 1$ edges of a tree on $d$ vertices, a connected forest.

## Sources

- The result is derived here. S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), pp. 871–932, doi:10.1111/rssb.12355 (not read; unverified), read in arXiv:1812.01734v2, the same authors' text under the same title, whose numbering and page numbers are used, state without proof that a tree is decomposable, with cliques of two vertices and separators of one vertex (§4.1, p. 11); the notions of separation and decomposability follow their Definition 3 (Appendix A, p. 25), and that of separators their running intersection property (44) (Appendix A, p. 26). <https://arxiv.org/abs/1812.01734v2>
