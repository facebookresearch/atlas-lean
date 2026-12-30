# Homogeneity of the marginals of an exponent measure density

Let $\Lambda$ be the exponent measure of a [multivariate Pareto vector](multivariate-pareto-distribution.md) on $\mathcal L = \{y \in [0, \infty)^d : \|y\|_\infty \gt 1\}$, with $V = \{1, \dots, d\}$, and suppose that $\Lambda$ has a Lebesgue density $\lambda$ that is continuous on $(0, \infty)^d$. For nonempty $I \subseteq V$ let $\lambda_I(y_I) = \int_{[0, \infty)^{d - |I|}} \lambda(y)\, dy_{V \setminus I}$, for $y_I \in (0, \infty)^{|I|}$, with values in $[0, \infty]$; for $I = V$ this is $\lambda$ itself.

**Theorem (Engelke and Hitz).** For every nonempty $I \subseteq V$, every $t \gt 0$ and every $y_I \in (0, \infty)^{|I|}$,

$$
\lambda_I(t\, y_I) = t^{-(|I| + 1)}\, \lambda_I(y_I).
$$

## Expansion

Engelke and Hitz state this without proof; they give only the pointer that the homogeneity of $\lambda$ follows from max-stability (§2.2, p. 4). No proof of it is read here.

## Depends on

- [Multivariate Pareto distribution and threshold stability](multivariate-pareto-distribution.md)

## Proof depends on

Dependencies not recorded.

## Sources

- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), pp. 871–932, doi:10.1111/rssb.12355 (not read; unverified), read in arXiv:1812.01734v2, the same authors' text under the same title, whose numbering and page numbers are used: the homogeneity (L1) of an exponent measure density, with the pointer to max-stability, and the homogeneity of its marginals (5) of order $-(|I| + 1)$ (§2.2, p. 4). Conventions: the source states these properties for any exponent measure with a Lebesgue density (§2.2, p. 4); the page takes a density continuous on $(0, \infty)^d$, a special case, so that the identity holds at every point with positive coordinates. <https://arxiv.org/abs/1812.01734v2>
