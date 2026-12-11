# Densities of the single-exceedance vectors

Conditioning a multivariate Pareto vector with exponent measure density $\lambda$ on its $k$-th coordinate exceeding $1$ gives a vector on a product space whose density is $\lambda$ itself, and whose marginal on any set of coordinates containing $k$ has the marginal $\lambda_I$ as density.

Let $d \ge 2$ and $V = \{1, \dots, d\}$, and let $Y$ be a $d$-dimensional multivariate Pareto vector whose exponent measure $\Lambda$ is absolutely continuous, with [exponent measure density](exponent-measure-density.md) $\lambda$ and marginals $\lambda_I$. For $k \in V$, let $Y^{(k)}$ be $Y$ conditioned on the event $\{Y_k > 1\}$, as in [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md); it takes values in the product space $\mathcal{L}^{(k)} = \{y \in [0, \infty)^d : y_k > 1\}$. Then:

1. $Y^{(k)}$ has the Lebesgue density $f^{(k)}(y) = \lambda(y)$ for $y \in \mathcal{L}^{(k)}$. In particular, the densities $f^{(1)}, \dots, f^{(d)}$ agree with $\lambda$ wherever their supports overlap.
2. For every $I \subseteq V$ with $k \in I$, the marginal $Y^{(k)}_I = (Y^{(k)}_i)_{i \in I}$ has the density $\lambda_I(y_I)$ for $y_I \in \mathcal{L}^{(k)}_I = \{y_I \in [0, \infty)^{|I|} : y_k > 1\}$.

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)
- [Exponent measure density and its marginals](exponent-measure-density.md)

## Proof depends on

- [Homogeneity and normalisation of exponent measure densities](exponent-measure-density-homogeneity.md)

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355); locators from the authors' version [arXiv:1812.01734v2](https://arxiv.org/abs/1812.01734v2): Section 3, pp. 7–8, Eq. (16) and the display after it. The source writes $Y^k$, $f^k$ and $L^k$ for $Y^{(k)}$, $f^{(k)}$ and $\mathcal{L}^{(k)}$.
