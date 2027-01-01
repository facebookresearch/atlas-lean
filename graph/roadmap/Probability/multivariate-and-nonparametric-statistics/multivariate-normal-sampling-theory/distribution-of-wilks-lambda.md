# Distribution of Wilks' Lambda

Wilks' likelihood ratio statistic for multivariate linear hypotheses is exactly distributed as a product of independent beta variables, and a logarithmic transformation gives Bartlett's chi-square approximation.

**Theorem (Wilks).** Let $E \sim W_p(m, \Sigma)$ and $H \sim W_p(q, \Sigma)$ be independent, with $\Sigma$ positive definite, integers $m \ge p$ and $q \ge 1$, and let

$$
\Lambda = \frac{\det E}{\det(E + H)} \in (0, 1].
$$

The law of $\Lambda$ does not depend on $\Sigma$, and

$$
\Lambda \overset{d}{=} \prod_{i=1}^p B_i, \qquad B_i \sim \operatorname{Beta}\Bigl(\frac{m - i + 1}{2}, \frac{q}{2}\Bigr) \text{ independent}.
$$

Moreover, as $m \to \infty$ with $p, q$ fixed, $-\bigl(m - \tfrac{p - q + 1}{2}\bigr)\log\Lambda \rightsquigarrow \chi^2_{pq}$ (Bartlett's approximation, with error $O(m^{-2})$). In the multivariate linear model, $\Lambda$ is the likelihood ratio statistic (to the power $2/n$) for a linear hypothesis, with $E$ the residual and $H$ the hypothesis sum-of-squares-and-products matrices.

## Expansion

The node needs: invariance under $(E, H) \mapsto (AEA^\top, AHA^\top)$, reducing to $\Sigma = I$; the Bartlett decomposition of $E + H$ and a sequential conditioning argument (or the representation of $\Lambda$ as a product of ratios of successive conditional residual variances), each ratio being a Beta variable independent of the others; and, for the chi-square approximation, the moments $\mathbb{E}\Lambda^h$ as ratios of multivariate gamma functions, expanded by Stirling's formula (Box's method).

## Depends on

- [Matrix Law](../../linear-models-multivariate/finite-real-wishart-matrices/matrix-law.md)
- [Rank criterion](../../linear-models-multivariate/cochran-s-theorem/cochran-rank-criterion.md)

## Proof depends on

- [Matrix Law](../../linear-models-multivariate/finite-real-wishart-matrices/matrix-law.md)
- [Rank criterion](../../linear-models-multivariate/cochran-s-theorem/cochran-rank-criterion.md)
- [Bartlett decomposition of the Wishart distribution](bartlett-decomposition-of-the-wishart-distribution.md)
- [Wishart law of the sample covariance matrix](wishart-law-of-the-sample-covariance.md)

## Sources

- S. S. Wilks, "Certain generalizations in the analysis of variance", *Biometrika*, 1932, Section 4, <https://doi.org/10.2307/2331979>.
