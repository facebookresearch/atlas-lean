# Density of an extremal graphical model on a tree

Let $T = (V, E)$ be a tree on $V = \{1, \dots, d\}$ with $d \ge 2$, and let $Y$ be a [multivariate Pareto vector](multivariate-pareto-distribution.md) on $\mathcal L = \{y \in [0, \infty)^d : \|y\|_\infty \gt 1\}$ that forms an [extremal graphical model](extremal-conditional-independence.md) on $T$ and whose exponent measure $\Lambda$ has a Lebesgue density $\lambda$ that is positive and continuous on $(0, \infty)^d$, so that the law of $Y$ has the density $f_Y = \lambda / \Lambda(\mathcal L)$ on $\mathcal L$. For nonempty $I \subseteq V$ let $\lambda_I(y_I) = \int_{[0, \infty)^{d - |I|}} \lambda(y)\, dy_{V \setminus I}$, for $y_I \in (0, \infty)^{|I|}$, be the marginal of $\lambda$ on the coordinates in $I$; assume that each $\lambda_I$ is positive and continuous on $(0, \infty)^{|I|}$, and write $\lambda_{ij} = \lambda_{\{i, j\}}$. Then for every $y \in \mathcal L \cap (0, \infty)^d$

$$f_Y(y) = \frac{1}{\Lambda(\mathcal L)} \prod_{\{i, j\} \in E} \frac{\lambda_{ij}(y_i, y_j)}{y_i^{-2}\, y_j^{-2}} \prod_{i \in V} y_i^{-2}.$$

## Expansion

Pages needed: a tree as a connected decomposable graph whose maximal cliques are its edges and whose separators, in a running intersection order, are single vertices, vertex $i$ occurring $\deg(i) - 1$ times (§4.1, p. 11); and the univariate marginals $\lambda_{\{i\}}(y) = y^{-2}$ for $y \gt 0$, from the $(-1)$-homogeneity and the unit marginal tails of $\Lambda$ (§2.2, p. 4).

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)
- [Tree (undirected simple graph)](../../../GraphTheory/paths-cycles-connectivity/trees/tree.md)

## Proof depends on

- [Extremal Hammersley–Clifford theorem on decomposable graphs](extremal-graphical-models-on-decomposable-graphs-factorize.md): with the edges as cliques and single vertices as separators.

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), pp. 871–932, doi:10.1111/rssb.12355 (not read; unverified), read in arXiv:1812.01734v2, the same authors' text under the same title, whose numbering and page numbers are used: the univariate marginals $\lambda_{\{i\}}(y_i) = y_i^{-2}$ (§2.2, p. 4); the factorization (23) for trees (§4.1, p. 11). <https://arxiv.org/abs/1812.01734v2>
