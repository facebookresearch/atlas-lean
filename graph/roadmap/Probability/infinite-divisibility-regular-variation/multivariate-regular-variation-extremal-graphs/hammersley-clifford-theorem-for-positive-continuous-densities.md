# Hammersley–Clifford theorem for positive continuous densities

Take a graph $G = (V, E)$ with undirected edges on a finite set $V$, and let $X = (X_i)_{i \in V}$ be a random vector with a Lebesgue density $f$ on $\mathbb R^V$ that is positive and continuous on an open box $O = \times_{i \in V} O_i$ and vanishes outside it; for $I \subseteq V$ let $f_I$ be the density of $X_I$, assumed positive and continuous on $\times_{i \in I} O_i$, with $f_\emptyset = 1$. Conditional independence is meant in the sense of [regular conditional distributions](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md) and [independence of σ-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md); conditional independence given $X_\emptyset$ means independence. A set $S$ of vertices separates a set $U$ from a set $W$ in a graph if every path in the graph from a vertex of $U$ to a vertex of $W$ meets $S$. A graph is called decomposable when it is complete, or when its vertex set splits into disjoint sets $V_1$, $S$, $V_2$ with $V_1$ and $V_2$ nonempty, $S$ complete and separating $V_1$ from $V_2$, and the subgraphs induced on $V_1 \cup S$ and on $S \cup V_2$ decomposable. $X$ is *pairwise Markov* relative to $G$ if $X_i$ and $X_j$ are conditionally independent given $X_{V \setminus \{i, j\}}$ for all distinct non-adjacent $i$ and $j$, and *globally Markov* relative to $G$ if $X_A$ and $X_B$ are conditionally independent given $X_C$ for all disjoint $A, B, C \subseteq V$ with $A$ and $B$ nonempty such that $C$ separates $A$ from $B$ in $G$.

**Theorem.** The following are equivalent:

1. $X$ is pairwise Markov relative to $G$;
2. $X$ is globally Markov relative to $G$;
3. there are functions $\psi_C$, one for each maximal clique $C$ of $G$, with $f(x) = \prod_C \psi_C(x_C)$ for every $x \in O$.

If moreover $G$ is connected and decomposable, with maximal cliques $C_1, \dots, C_m$ listed in an order with the running intersection property: for each $j = 2, \dots, m$, the set $D_j = C_j \cap (C_1 \cup \dots \cup C_{j-1})$ is contained in $C_i$ for some $i \lt j$, then they are also equivalent to

4. $f(x) = \prod_{j=1}^{m} f_{C_j}(x_{C_j}) \big/ \prod_{j=2}^{m} f_{D_j}(x_{D_j})$ for every $x \in O$.

## Expansion

Engelke and Hitz cite S. L. Lauritzen, *Graphical models*, Oxford University Press, 1996, Theorem 3.9 (not read; unverified), for this theorem (§2.3, p. 7); no proof of it is read here.

## Depends on

- [Regular conditional distribution](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)
- [Independence of sigma-fields](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Graph separation](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/markov-random-fields-gibbs-factorization-and-the/separated-by.md)

## Proof depends on

Dependencies not recorded.

## Sources

- S. L. Lauritzen, *Graphical models*, Oxford University Press, 1996, Theorem 3.9 (not read; unverified).
- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), pp. 871–932, doi:10.1111/rssb.12355 (not read; unverified), read in arXiv:1812.01734v2, the same authors' text under the same title, whose numbering and page numbers are used: the theorem for positive continuous densities on a product space, with conditional independence in their density form (13), as (14) and (15), credited to Lauritzen (§2.3, p. 7), with (15) used as the classical Hammersley–Clifford theorem in the proof of Theorem 1 (Appendix F, p. 30); separation and decomposable graphs (Definition 3, Appendix A, p. 25) and the running intersection property ((44), Appendix A, p. 26). <https://arxiv.org/abs/1812.01734v2>
