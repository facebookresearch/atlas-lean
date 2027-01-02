# Distribution of Hotelling's T-squared statistic

Hotelling's $T^2$ statistic, the multivariate analogue of Student's $t$, has an exactly scaled $F$ distribution under multivariate normal sampling, which gives exact tests and confidence ellipsoids for a mean vector.

**Theorem (Hotelling).** Let $X_1, \dots, X_n$ be i.i.d. $N_p(\mu, \Sigma)$ with $\Sigma$ positive definite and $n > p$. Let $\bar X = n^{-1}\sum_i X_i$ and $S = (n-1)^{-1}\sum_i (X_i - \bar X)(X_i - \bar X)^\top$, which is almost surely positive definite. For $\mu_0 \in \mathbb{R}^p$ define

$$
T^2 = n\, (\bar X - \mu_0)^\top S^{-1} (\bar X - \mu_0).
$$

Then

$$
\frac{n - p}{p(n-1)}\, T^2 \sim F_{p,\, n-p}\bigl(\delta\bigr), \qquad \delta = n\,(\mu - \mu_0)^\top \Sigma^{-1} (\mu - \mu_0),
$$

the noncentral $F$ distribution with $p$ and $n - p$ degrees of freedom and noncentrality $\delta$; under $\mu = \mu_0$ it is the central $F_{p, n-p}$ distribution.

## Expansion

The node needs: independence of $\bar X$ and $S$ with $\sqrt n(\bar X - \mu) \sim N_p(0, \Sigma)$ and $(n-1)S \sim W_p(n-1, \Sigma)$; invariance of $T^2$ under $X \mapsto A X$, $\mu_0 \mapsto A\mu_0$ with $A$ invertible, reducing to $\Sigma = I$; for a fixed vector $y \ne 0$, the law of $y^\top y / y^\top W^{-1} y$ for $W \sim W_p(m, I)$ with $m \ge p$, which is $\chi^2_{m - p + 1}$ independent of $y$ (a consequence of the Bartlett decomposition after rotating $y$ to the first axis); and the ratio of independent (noncentral) chi-squares giving the $F$ law.

## Depends on

- [Exact coverage of the one-sample t interval](../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/normal-theory/one-sample-t-interval-coverage-eq.md)
- [Matrix Law](../../linear-models-multivariate/finite-real-wishart-matrices/matrix-law.md)

## Proof depends on

- [Exact coverage of the one-sample t interval](../../linear-models-multivariate/student-s-t-and-snedecor-s-f-distributions/normal-theory/one-sample-t-interval-coverage-eq.md)
- [Matrix Law](../../linear-models-multivariate/finite-real-wishart-matrices/matrix-law.md)
- [Wishart law of the sample covariance matrix](wishart-law-of-the-sample-covariance.md)
- [Bartlett decomposition of the Wishart distribution](bartlett-decomposition-of-the-wishart-distribution.md)

## Sources

- H. Hotelling, "The generalization of Student's ratio", *The Annals of Mathematical Statistics*, 1931, Section 3, <https://doi.org/10.1214/aoms/1177732979>.
