# Homogeneity and normalisation of exponent measure densities

The density of the exponent measure of a $d$-dimensional multivariate Pareto distribution is homogeneous of order $-(d+1)$ and has unit marginal tails; its marginal on $|I|$ coordinates is homogeneous of order $-(|I|+1)$, and its univariate marginals are $y \mapsto y^{-2}$.

Let $d \ge 2$ and $V = \{1, \dots, d\}$, and let $\Lambda$ be the exponent measure of a $d$-dimensional [multivariate Pareto distribution](multivariate-pareto-distribution.md), absolutely continuous with [exponent measure density](exponent-measure-density.md) $\lambda$ and marginals $\lambda_I$. Then:

1. **Homogeneity.** For every $t > 0$, $\lambda(t y) = t^{-(d+1)} \lambda(y)$ for Lebesgue-almost every $y \in [0, \infty)^d \setminus \{0\}$.
2. **Normalised marginals.** For every $i \in V$,

    $$
    \int_{\{y \in [0, \infty)^d : \, y_i > 1\}} \lambda(y) \, dy = 1.
    $$

3. For every nonempty $I \subseteq V$ and every $t > 0$, $\lambda_I(t y_I) = t^{-(|I|+1)} \lambda_I(y_I)$ for Lebesgue-almost every $y_I \in [0, \infty)^{|I|} \setminus \{0\}$.
4. For every $i \in V$, $\lambda_{\{i\}}(y_i) = y_i^{-2}$ for Lebesgue-almost every $y_i > 0$.

## Depends on

- [Exponent measure density and its marginals](exponent-measure-density.md)
- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)

## Proof depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355); locators from the authors' version [arXiv:1812.01734v2](https://arxiv.org/abs/1812.01734v2): Section 2.2, p. 4, properties (L1) and (L2), which the source derives from max-stability and standard Fréchet margins and states for every $y$, and the sentence after Eq. (5) for items 3 and 4.
