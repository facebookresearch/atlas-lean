# Decomposable graphs and running-intersection orderings of cliques

A decomposable graph is one that is complete or splits, along a complete separating set, into two decomposable pieces. A running-intersection ordering of the cliques of a connected decomposable graph lists them so that each meets the union of the earlier ones inside a single earlier clique; these intersections are the separators of the ordering.

Let $G = (V, E)$ be an undirected graph without loops on a finite vertex set $V$. A path is a sequence of distinct vertices in which consecutive vertices are adjacent, and for $W \subseteq V$, $G_W$ is the subgraph induced on $W$.

- A set $C \subseteq V$ is **complete** if every two distinct vertices of $C$ are adjacent. A **clique** is a complete set that is not properly contained in another complete set.
- For disjoint $A, B, C \subseteq V$, the set $B$ **separates** $A$ from $C$ if every path from a vertex of $A$ to a vertex of $C$ contains a vertex of $B$.
- A triple $(A, B, C)$ of pairwise disjoint subsets of $V$ with $V = A \cup B \cup C$ is a **decomposition** of $G$ into the components $G_{A \cup B}$ and $G_{B \cup C}$ if $B$ separates $A$ from $C$ and $B$ is complete. The decomposition is **proper** if $A$ and $C$ are both nonempty.
- $G$ is **decomposable** if it is complete or if it has a proper decomposition $(A, B, C)$ into decomposable subgraphs $G_{A \cup B}$ and $G_{B \cup C}$.
- Let $G$ be connected and decomposable. An ordering $C_1, \dots, C_m$ of its cliques has the **running intersection property** if, for every $i = 2, \dots, m$, the set

    $$
    D_i = C_i \cap \bigcup_{j = 1}^{i - 1} C_j
    $$

    is contained in $C_k$ for some $k < i$. The sets $D_2, \dots, D_m$ are the **separators** of the ordering. They need not be distinct, and they form a multiset.

The separator $B$ in a decomposition may be empty. A complete graph has the single clique $V$ and no separators.

## Depends on

- [Finite simple graph](../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355); locators from the authors' version [arXiv:1812.01734v2](https://arxiv.org/abs/1812.01734v2): Section 2.3, p. 6 (complete sets and cliques); Appendix A, Definition 3, p. 25 (decompositions and decomposability), and Eq. (44), p. 26 (the running intersection property and the multiset of separators).
- R. Evans, *Graphical Models*, lecture notes, University of Oxford, Michaelmas 2023, [version of 12 November 2023](https://www.stats.ox.ac.uk/~evans/gms/lecturenotes_23.pdf), Definitions 4.3 (separation), 4.8 (cliques), 4.13 (decompositions), 4.15 (decomposable graphs) and 4.16 (running intersection property), pp. 18–22, and Section 4.5 (separator sets), p. 24.
