# Extremal Hammersley–Clifford theorem on decomposable graphs

Let $G = (V, E)$ be a graph on $V = \{1, \dots, d\}$. A set $S \subseteq V$ separates $U \subseteq V$ from $W \subseteq V$ in $G$ if every path in $G$ from a vertex of $U$ to a vertex of $W$ meets $S$. Assume that $G$ is decomposable: $G$ is complete, or $V$ splits into disjoint sets $V_1$, $S$, $V_2$ with $V_1$ and $V_2$ nonempty, $S$ complete and separating $V_1$ from $V_2$, and the subgraphs induced on $V_1 \cup S$ and on $S \cup V_2$ decomposable. When $G$ is connected, let $C_1, \dots, C_m$ be its maximal cliques and $D_2, \dots, D_m$ its separators, listed in an order with the running intersection property: $D_j = C_j \cap (C_1 \cup \dots \cup C_{j-1}) \subseteq C_i$ for some $i \lt j$. Let $Y$ be a [multivariate Pareto vector](multivariate-pareto-distribution.md) on $\mathcal L = \{y \in [0, \infty)^d : \|y\|_\infty \gt 1\}$ whose exponent measure $\Lambda$ has a Lebesgue density $\lambda$ that is positive and continuous on $(0, \infty)^d$, so that the law of $Y$ has the density $f_Y = \lambda / \Lambda(\mathcal L)$ on $\mathcal L$. For nonempty $I \subseteq V$ let $\lambda_I(y_I) = \int_{[0, \infty)^{d - |I|}} \lambda(y)\, dy_{V \setminus I}$, for $y_I \in (0, \infty)^{|I|}$, be the marginal of $\lambda$ on the coordinates in $I$, and assume that each $\lambda_I$ is positive and continuous on $(0, \infty)^{|I|}$.

**Theorem (Engelke and Hitz).** The following are equivalent:

1. $Y$ is an [extremal graphical model](extremal-conditional-independence.md) on $G$, that is, $Y_i$ and $Y_j$ are extremally conditionally independent given $Y_{V \setminus \{i, j\}}$ for all distinct non-adjacent $i$ and $j$;
2. $Y_A$ and $Y_B$ are extremally conditionally independent given $Y_C$ for all disjoint $A, B, C \subseteq V$ with $A$ and $B$ nonempty such that $C$ separates $A$ from $B$ in $G$;
3. $G$ is connected and, for every $y \in \mathcal L \cap (0, \infty)^d$,

    $$f_Y(y) = \frac{1}{\Lambda(\mathcal L)} \cdot \frac{\prod_{j=1}^{m} \lambda_{C_j}(y_{C_j})}{\prod_{j=2}^{m} \lambda_{D_j}(y_{D_j})}.$$

When these hold, $G$ is connected.

## Expansion

Pages needed: the marginal densities of the vectors $Y^{(k)}$, by which $Y^{(k)}_I$ has the density $\lambda_I$ on $\{y_I : y_k \gt 1\}$ when $k \in I$ (§3, pp. 7–8) and a density that is positive and continuous on $(0, \infty)^{|I|}$ when $k \notin I$; the homogeneity of each marginal $\lambda_I$ of order $-(|I| + 1)$ (§2.2, p. 4); and the same integration over the last clique, repeated, by which the marginal densities of $Y^{(k)}$ on $C_1 \cup \dots \cup C_j$, for every $j \lt m$, factorize over $C_1, \dots, C_j$ in the same way (Appendix F, p. 30).

## Remarks

The source's claims beyond the statement above. For graphs that are not decomposable, the source expects the density still to factorize over the cliques, with factors that are no longer marginal densities, and leaves open whether these factors can be chosen homogeneous (Remark 2, p. 9). It also shows that positive continuous exponent measure densities on the cliques and separators of a connected decomposable graph that agree on each separator, in the sense that integrating a clique density over the coordinates outside a separator inside it gives the separator density, combine by the quotient above into a valid exponent measure density, whose multivariate Pareto law is an extremal graphical model on $G$ (Corollary 1, p. 10).

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)
- [Graph separation](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/markov-random-fields-gibbs-factorization-and-the/separated-by.md)

## Proof depends on

- [Extremal conditional independence from one conditioning coordinate](extremal-conditional-independence-from-one-conditioning-coordinate.md): for the separator $D_m$, which separates $C_m \setminus D_m$ from the remaining vertices.
- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md): for the connectedness of $G$.
- [Hammersley–Clifford theorem for positive continuous densities](hammersley-clifford-theorem-for-positive-continuous-densities.md): for the Markov properties of each $Y^{(k)}$ and the factorization of its density over cliques and separators.
- [Running intersection order of a connected decomposable graph](running-intersection-order-of-a-connected-decomposable-graph.md): for the order of the cliques, the separation by $D_m$ and the induction on the number of cliques, which runs over the marginal densities of $Y^{(k)}$ on $C_1 \cup \dots \cup C_j$, $j \lt m$, named in the Expansion.
- [Integrating a clique–separator factorization over the last clique](integrating-a-clique-separator-factorization-over-the-last-clique.md): for the first step of that induction, passing the factorization to $C_1 \cup \dots \cup C_{m-1}$.

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), pp. 871–932, doi:10.1111/rssb.12355 (not read; unverified), read in arXiv:1812.01734v2, the same authors' text under the same title, whose numbering and page numbers are used: the pairwise and global Markov properties and Definition 2 (§4, p. 9); Theorem 1 and Remark 2 (§4, p. 9); Corollary 1 (§4, p. 10); separation and decomposable graphs (Definition 3, Appendix A, p. 25) and the running intersection property (Appendix A, p. 26); the proof of Theorem 1 (Appendix F, pp. 29–30). <https://arxiv.org/abs/1812.01734v2>
