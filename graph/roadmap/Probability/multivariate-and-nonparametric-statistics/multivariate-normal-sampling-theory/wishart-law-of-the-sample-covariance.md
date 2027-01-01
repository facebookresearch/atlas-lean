# Wishart law of the sample covariance matrix

For a multivariate normal sample, the centred cross-product matrix is independent of the sample mean and has a Wishart distribution with $n - 1$ degrees of freedom, with an explicit density when $n > p$.

**Theorem (Wishart).** Let $X_1, \dots, X_n$ be i.i.d. $N_p(\mu, \Sigma)$ with $\Sigma$ positive definite and $n \ge 2$, and let $A = \sum_{i=1}^n (X_i - \bar X)(X_i - \bar X)^\top$. Then $A$ is independent of $\bar X$ and $A \sim W_p(n - 1, \Sigma)$, the law of $\sum_{i=1}^{n-1} Y_i Y_i^\top$ for i.i.d. $Y_i \sim N_p(0, \Sigma)$. If $n - 1 \ge p$, then $A$ is almost surely positive definite and has density with respect to Lebesgue measure on the cone of positive definite matrices

$$
f(A) = \frac{\det(A)^{(n-p-2)/2} \exp\bigl(-\tfrac12 \operatorname{tr}(\Sigma^{-1} A)\bigr)}{2^{(n-1)p/2} \det(\Sigma)^{(n-1)/2}\, \Gamma_p\bigl(\tfrac{n-1}{2}\bigr)},
$$

where $\Gamma_p(a) = \pi^{p(p-1)/4}\prod_{j=1}^p \Gamma\bigl(a - \tfrac{j-1}{2}\bigr)$ is the multivariate gamma function.

## Expansion

The node needs: an orthogonal (Helmert) transformation of the sample turning $X_1, \dots, X_n$ into $\sqrt n\bar X$ and $n-1$ independent $N_p(0, \Sigma)$ vectors, giving independence and the Wishart representation (multivariate Cochran theorem); almost sure positive definiteness when $n - 1 \ge p$; and the density, obtained by whitening, that is, by passing to $\Sigma^{-1/2}A\Sigma^{-1/2} \sim W_p(n-1, I_p)$, and then from the Bartlett decomposition $\Sigma^{-1/2}A\Sigma^{-1/2} = TT^\top$ via the Jacobian of $T \mapsto TT^\top$, which is $2^p\prod_i t_{ii}^{p - i + 1}$, together with the chi laws of its positive diagonal entries and the standard normal laws of its strictly lower entries.

## Depends on

- [Matrix Law](../../linear-models-multivariate/finite-real-wishart-matrices/matrix-law.md)
- [Rank criterion](../../linear-models-multivariate/cochran-s-theorem/cochran-rank-criterion.md)

## Proof depends on

- [Matrix Law](../../linear-models-multivariate/finite-real-wishart-matrices/matrix-law.md)
- [Rank criterion](../../linear-models-multivariate/cochran-s-theorem/cochran-rank-criterion.md)
- [Bartlett decomposition of the Wishart distribution](bartlett-decomposition-of-the-wishart-distribution.md)

## Sources

- J. Wishart, "The generalised product moment distribution in samples from a normal multivariate population", *Biometrika*, 1928, Section 3, <https://doi.org/10.2307/2331939>.
