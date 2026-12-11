# No extremal independence between complementary blocks under a positive density

For a multivariate Pareto vector with a positive continuous density, no single-exceedance vector splits into two independent blocks of coordinates, so two complementary blocks of coordinates are never extremally independent.

Let $d \ge 2$, $V = \{1, \dots, d\}$ and $\mathcal{L} = \{y \in [0, \infty)^d : \|y\|_\infty > 1\}$. Let $Y$ follow a [multivariate Pareto distribution](multivariate-pareto-distribution.md) whose exponent measure $\Lambda$ is absolutely continuous, with [exponent measure density](exponent-measure-density.md) $\lambda$, and suppose that $Y$ has a positive and continuous density $f_Y = \lambda / \Lambda(\mathcal{L})$ on $\mathcal{L}$. For $k \in V$, let $Y^{(k)}$ be $Y$ conditioned on $\{Y_k > 1\}$. Let $A$ and $C$ be nonempty disjoint subsets of $V$ with $A \cup C = V$. Then for every $k \in V$, the blocks $Y^{(k)}_A$ and $Y^{(k)}_C$ are not independent. In particular, $Y_A$ and $Y_C$ are not extremally independent: $Y_A \perp_e Y_C$, [extremal conditional independence](extremal-conditional-independence.md) with empty conditioning set, fails.

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Extremal conditional independence and extremal graphical models](extremal-conditional-independence.md)
- [Exponent measure density and its marginals](exponent-measure-density.md)

## Proof depends on

- [Densities of the single-exceedance vectors](single-exceedance-density.md)
- [Homogeneity and normalisation of exponent measure densities](exponent-measure-density-homogeneity.md)
- [Markov properties of positive densities on decomposable graphs](markov-properties-of-positive-densities.md)

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355); locators from the authors' version [arXiv:1812.01734v2](https://arxiv.org/abs/1812.01734v2): Section 3, p. 8, the paragraph after Proposition 1; Appendix F, p. 29, the first paragraph of the proof of Theorem 1, which uses it for a single $k$.
