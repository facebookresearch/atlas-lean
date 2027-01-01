# Density of a coordinate exceedance of a multivariate Pareto vector

Let $Y$ be a random vector with a [multivariate Pareto distribution](multivariate-pareto-distribution.md) on $\mathcal L = \{y \in [0, \infty)^d : \|y\|_\infty \gt 1\}$, with $V = \{1, \dots, d\}$, whose exponent measure $\Lambda$ has a Lebesgue density $\lambda$ on $[0, \infty)^d \setminus \{0\}$. For $k \in V$ let $Y^{(k)}$ be $Y$ conditioned on $\{Y_k \gt 1\}$, and $\mathcal L^{(k)} = \{y \in [0, \infty)^d : y_k \gt 1\}$. For nonempty $I \subseteq V$ let $\lambda_I(y_I) = \int_{[0, \infty)^{d - |I|}} \lambda(y)\, dy_{V \setminus I}$, for $y_I \in [0, \infty)^{|I|}$ with $y_I \ne 0$, be the marginal of $\lambda$ on the coordinates in $I$.

**Theorem (Engelke and Hitz).** For every $k \in V$, $Y^{(k)}$ has the Lebesgue density $y \mapsto \lambda(y)\, \mathbf 1\{y \in \mathcal L^{(k)}\}$. For $k \in I \subseteq V$, the vector $Y^{(k)}_I$ has the Lebesgue density $y_I \mapsto \lambda_I(y_I)\, \mathbf 1\{y_I \in [0, \infty)^{|I|},\ y_k \gt 1\}$.

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)

## Proof depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md): for $P(Y_k \gt 1) = 1 / \Lambda(\mathcal L)$.
- [Marginal of a measure with density on a finite product](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/products-of-measures-with-densities/map-remove-nth-with-density.md): for the marginal densities, deleting the coordinates outside $I$ one at a time.

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), pp. 871–932, doi:10.1111/rssb.12355 (not read; unverified), read in arXiv:1812.01734v2, the same authors' text under the same title, whose numbering and page numbers are used: the vectors $Y^{(k)}$, their densities (16) and their marginals (§3, pp. 7–8). <https://arxiv.org/abs/1812.01734v2>
