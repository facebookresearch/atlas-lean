# Upper tail dependence coefficient and extremal correlation

The upper tail dependence coefficient $\chi(X, Y)$ measures the limiting conditional probability that one coordinate of a bivariate random vector exceeds a high marginal quantile given that the other does, distinguishing asymptotic dependence from asymptotic independence.

Let $(X, Y)$ be a real bivariate random vector whose marginal cumulative distribution functions $F_X$ and $F_Y$ are continuous, so that $U = F_X(X)$ and $V = F_Y(Y)$ are uniformly distributed on $(0, 1)$ with joint survival function of the copula $\bar{C}(u, v) = \mathbb{P}(U > u, V > v)$. The **upper tail dependence coefficient** (also called the **extremal correlation**) of $(X, Y)$ is defined as

$$
\chi(X, Y) = \lim_{u \to 1^-} \mathbb{P}\bigl(F_Y(Y) > u \mid F_X(X) > u\bigr) = \lim_{u \to 1^-} \frac{\mathbb{P}\bigl(F_X(X) > u,\, F_Y(Y) > u\bigr)}{1 - u} \in [0, 1],
$$

whenever this limit exists. Because $F_X$ is continuous, $\mathbb{P}(F_X(X) > u) = 1 - u > 0$ for every $u \in (0, 1)$, so the conditional probability is well defined for all $u < 1$ and symmetric: $\chi(X, Y) = \chi(Y, X)$.

The pair $(X, Y)$ is called **asymptotically independent** if $\chi(X, Y) = 0$ (which holds, for instance, for every bivariate Gaussian vector with correlation $\rho < 1$) and **asymptotically dependent** if $\chi(X, Y) > 0$. When the standardized Pareto vector $(1/(1 - F_X(X)),\, 1/(1 - F_Y(Y)))$ is multivariate regularly varying on $[0, \infty)^2 \setminus \{0\}$ with index $1$ and exponent measure $\Lambda$ having unit margins $\Lambda(\{y : y_j > 1\}) = 1$, the extremal correlation satisfies

$$
\chi(X, Y) = \Lambda\bigl((1, \infty)^2\bigr) = 2 - \Lambda\bigl(\{y \in [0, \infty)^2 : \max(y_1, y_2) > 1\}\bigr).
$$

## Depends on

- [Probability integral transform](../../distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)
- [Sklar's theorem for continuous margins](../../distributions/distribution-functions/copulas/exists-unique-is-copula-measure-real-iic.md)
- [Multivariate regular variation and exponent measure](multivariate-regular-variation.md)

## Proof depends on

- [Probability integral transform](../../distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)
- [Sklar's theorem for continuous margins](../../distributions/distribution-functions/copulas/exists-unique-is-copula-measure-real-iic.md)

## Sources

- S. Coles, J. Heffernan, and J. Tawn, *Dependence measures for extreme value analyses*, Extremes 2 (1999), 339–365, [DOI:10.1023/A:1009963131610](https://doi.org/10.1023/A:1009963131610), Section 2.
- L. de Haan and A. Ferreira, *Extreme Value Theory: An Introduction*, Springer (2006), [DOI:10.1007/0-387-34471-3](https://doi.org/10.1007/0-387-34471-3), Chapter 6, Section 6.2.
- S. Engelke and A. S. Hitz, *Graphical models for extremes*, Journal of the Royal Statistical Society Series B 82 (2020), 871–932, [DOI:10.1111/rssb.12355](https://doi.org/10.1111/rssb.12355), Section 6.
