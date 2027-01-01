# Univariate marginals of a normalized exponent measure density

Let $Y$ be a [multivariate Pareto vector](multivariate-pareto-distribution.md) on $\mathcal L = \{y \in [0, \infty)^d : \|y\|_\infty \gt 1\}$, with $V = \{1, \dots, d\}$, whose exponent measure $\Lambda$ has a Lebesgue density $\lambda$ that is positive and continuous on $(0, \infty)^d$. For $i \in V$ let $\lambda_{\{i\}}(y_i) = \int_{[0, \infty)^{d - 1}} \lambda(y)\, dy_{V \setminus \{i\}}$, for $y_i \gt 0$, be the univariate marginal of $\lambda$ on the coordinate $i$.

**Theorem (Engelke and Hitz).** $\lambda_{\{i\}}(y_i) = y_i^{-2}$ for every $y_i \gt 0$.

## Expansion

Pages needed: the homogeneity $\lambda_{\{i\}}(t y_i) = t^{-2} \lambda_{\{i\}}(y_i)$ for $t, y_i \gt 0$, from that of $\lambda$ (§2.2, p. 4).

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)

## Proof depends on

- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): for $\int_1^\infty \lambda_{\{i\}}(s)\, ds = \Lambda(\{y : y_i \gt 1\}) = 1$, the integrand $\lambda\, \mathbf 1\{y_i \gt 1\}$ being integrable.

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), pp. 871–932, doi:10.1111/rssb.12355 (not read; unverified), read in arXiv:1812.01734v2, the same authors' text under the same title, whose numbering and page numbers are used: the marginals (5) of the exponent measure density and the identity $\lambda_{\{i\}}(y_i) = y_i^{-2}$, which the source derives from the homogeneity (L1) and the normalization (L2) (§2.2, p. 4). <https://arxiv.org/abs/1812.01734v2>
