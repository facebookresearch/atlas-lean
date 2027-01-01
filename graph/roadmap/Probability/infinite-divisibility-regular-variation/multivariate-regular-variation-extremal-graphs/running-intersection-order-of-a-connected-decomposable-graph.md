# Running intersection order of a connected decomposable graph

A set $S$ of vertices separates a set $U$ from a set $W$ in a graph if every path in the graph from a vertex of $U$ to a vertex of $W$ meets $S$. A graph is called decomposable when it is complete, or when its vertex set splits into disjoint sets $V_1$, $S$, $V_2$ with $V_1$ and $V_2$ nonempty, $S$ complete and separating $V_1$ from $V_2$, and the subgraphs induced on $V_1 \cup S$ and on $S \cup V_2$ decomposable.

**Theorem.** Let $G$ be a connected decomposable undirected graph on a finite set of vertices. Its maximal cliques can be listed as $C_1, \dots, C_m$ in an order with the running intersection property: for each $j = 2, \dots, m$, the set $D_j = C_j \cap (C_1 \cup \dots \cup C_{j-1})$ is contained in $C_i$ for some $i \lt j$. In every such listing with $m \ge 2$, the set $D_m$ separates $C_m \setminus D_m$ from $(C_1 \cup \dots \cup C_{m-1}) \setminus D_m$ in $G$, and the subgraph induced on $C_1 \cup \dots \cup C_{m-1}$ is connected and decomposable, with maximal cliques $C_1, \dots, C_{m-1}$ in a listing with the same property.

## Expansion

Engelke and Hitz cite S. L. Lauritzen, *Graphical models*, Oxford University Press, 1996, Chapter 2 (not read; unverified), and P. J. Green and A. Thomas, Biometrika 100 (2013), pp. 91–110 (not read; unverified), for this ordering (Appendix A, p. 26); no proof of it is read here.

## Depends on

- [Graph separation](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/markov-random-fields-gibbs-factorization-and-the/separated-by.md)

## Proof depends on

Dependencies not recorded.

## Sources

- S. L. Lauritzen, *Graphical models*, Oxford University Press, 1996, Chapter 2 (not read; unverified).
- P. J. Green and A. Thomas, *Sampling decomposable graphs using a Markov chain on junction trees*, Biometrika 100 (2013), pp. 91–110, doi:10.1093/biomet/ass052 (not read; unverified).
- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), pp. 871–932, doi:10.1111/rssb.12355 (not read; unverified), read in arXiv:1812.01734v2, the same authors' text under the same title, whose numbering and page numbers are used: separation and decomposable graphs (Definition 3, Appendix A, p. 25); the ordering (44), credited to Lauritzen and to Green and Thomas, the clique $C_m$ meeting the earlier ones only in $D_m$ and the subgraph on $V \setminus (C_m \setminus D_m)$ (Appendix A, p. 26); the separation by $D_m$ (proof of Theorem 1, Appendix F, p. 30). <https://arxiv.org/abs/1812.01734v2>
