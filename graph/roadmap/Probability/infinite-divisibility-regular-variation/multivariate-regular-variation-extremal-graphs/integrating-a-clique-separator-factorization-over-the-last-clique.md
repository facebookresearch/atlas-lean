# Integrating a clique–separator factorization over the last clique

A set $S$ of vertices separates a set $U$ from a set $U'$ in a graph if every path in the graph from a vertex of $U$ to a vertex of $U'$ meets $S$. A graph is called decomposable when it is complete, or when its vertex set splits into disjoint sets $V_1$, $S$, $V_2$ with $V_1$ and $V_2$ nonempty, $S$ complete and separating $V_1$ from $V_2$, and the subgraphs induced on $V_1 \cup S$ and on $S \cup V_2$ decomposable.

Let $G$ be a connected decomposable undirected graph on $V = \{1, \dots, d\}$, with maximal cliques $C_1, \dots, C_m$, $m \ge 2$, listed in an order with the running intersection property: for each $j = 2, \dots, m$, the set $D_j = C_j \cap (C_1 \cup \dots \cup C_{j-1})$ is contained in $C_i$ for some $i \lt j$; let $W = C_1 \cup \dots \cup C_{m-1}$. Let $Y$ be a random vector with a [multivariate Pareto distribution](multivariate-pareto-distribution.md) on $\mathcal L = \{y \in [0, \infty)^d : \|y\|_\infty \gt 1\}$, let $k \in V$, and let $Y^{(k)}$ be $Y$ conditioned on $\{Y_k \gt 1\}$. Let $f^k$ be a Lebesgue density of $Y^{(k)}$ on $\mathbb R^V$ that vanishes outside an open box $O = \times_{i \in V} O_i$, and for $I \subseteq V$ let $f^k_I(y_I) = \int f^k(y)\, dy_{V \setminus I}$, with $f^k_\emptyset = 1$; assume that $f^k_{C_j}$ and $f^k_{D_j}$ are finite and positive on the corresponding sub-boxes of $O$ for every $j$.

**Theorem (Engelke and Hitz).** If $f^k(y) = \prod_{j=1}^{m} f^k_{C_j}(y_{C_j}) \big/ \prod_{j=2}^{m} f^k_{D_j}(y_{D_j})$ for every $y \in O$, then

$$
f^k_W(y_W) = \frac{\prod_{j=1}^{m-1} f^k_{C_j}(y_{C_j})}{\prod_{j=2}^{m-1} f^k_{D_j}(y_{D_j})} \quad \text{for every } y_W \in \times_{i \in W} O_i .
$$

## Expansion

Pages needed: the identity $\int f^k_{C_m}(y_{C_m})\, dy_{C_m \setminus D_m} = f^k_{D_m}(y_{D_m})$ at every point $y_{D_m}$, by which integrating a marginal over some of its coordinates gives the marginal on the others pointwise, not only up to a null set (Appendix F, p. 30).

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Graph separation](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/markov-random-fields-gibbs-factorization-and-the/separated-by.md)

## Proof depends on

None.

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), pp. 871–932, doi:10.1111/rssb.12355 (not read; unverified), read in arXiv:1812.01734v2, the same authors' text under the same title, whose numbering and page numbers are used: separation and decomposable graphs (Definition 3, Appendix A, p. 25) and the running intersection property ((44), Appendix A, p. 26); the vectors $Y^{(k)}$ and their densities $f^k$ (§3, pp. 7–8); the integration of the factorization of $f^k$ over the coordinates in $C_m \setminus D_m$ (proof of Theorem 1, Appendix F, p. 30). <https://arxiv.org/abs/1812.01734v2>
