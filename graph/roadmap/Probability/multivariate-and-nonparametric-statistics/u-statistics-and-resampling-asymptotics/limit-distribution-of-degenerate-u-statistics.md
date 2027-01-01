# Limit distribution of degenerate U-statistics

When the first Hoeffding projection of a square-integrable symmetric kernel of order two vanishes, its U-statistic converges at rate $n$ instead of $\sqrt n$ to an infinite weighted sum of centred chi-square variables determined by the spectrum of the kernel.

**Theorem (degenerate U-statistics).** Let $X_1, X_2, \dots$ be i.i.d. with law $P$ on a measurable space, let $h$ be a symmetric measurable kernel of order two with $\mathbb{E}h(X_1, X_2)^2 < \infty$ and $\theta = \mathbb{E}h(X_1, X_2)$, and suppose $h$ is degenerate: $\mathbb{E}[h(x, X_2)] = \theta$ for $P$-almost every $x$. Let $U_n = \binom{n}{2}^{-1}\sum_{i<j} h(X_i, X_j)$ and let $(\lambda_k)_{k \ge 1}$ be the eigenvalues (with multiplicity) of the Hilbert–Schmidt integral operator $g \mapsto \int (h(\cdot, y) - \theta) g(y)\, P(dy)$ on $L^2(P)$. Then $\sum_k \lambda_k^2 = \operatorname{Var} h(X_1, X_2) < \infty$ and

$$
n\,(U_n - \theta) \rightsquigarrow \sum_{k=1}^\infty \lambda_k\, (Z_k^2 - 1),
$$

where $Z_1, Z_2, \dots$ are i.i.d. standard normal (the series converges in $L^2$).

## Expansion

The node needs: the spectral decomposition of the centred kernel $h(x, y) - \theta = \sum_k \lambda_k \phi_k(x)\phi_k(y)$ in $L^2(P \otimes P)$, over the nonzero eigenvalues, with orthonormal eigenfunctions $\phi_k$ that have mean zero by degeneracy; for a kernel truncated to finitely many terms, the identity $n U_n^{(K)} = \frac{n}{n-1}\sum_{k \le K}\lambda_k[(n^{-1/2}\sum_i\phi_k(X_i))^2 - n^{-1}\sum_i\phi_k(X_i)^2]$, whose limit follows from the multivariate central limit theorem and the law of large numbers; and the exact identity $\mathbb{E}\bigl[\bigl(n((U_n - \theta) - U_n^{(K)})\bigr)^2\bigr] = \frac{2n}{n-1}\sum_{k > K}\lambda_k^2 \le 4\sum_{k > K}\lambda_k^2$, where $U_n^{(K)}$ is the U-statistic of the truncated centred kernel $\sum_{k \le K}\lambda_k\phi_k(x)\phi_k(y)$, for the centred degenerate remainder kernel, from the variance formula for degenerate U-statistics, to remove the truncation uniformly in $n$. Eigenfunctions are taken only for the nonzero eigenvalues, the spectrum being padded with zeros when there are finitely many.

## Depends on

- [U-statistic](../../nonparametric-survival/u-statistics/u-statistic.md)
- [Variance of a degenerate U-statistic](../../nonparametric-survival/u-statistics/variance-degenerate-rate.md)

## Proof depends on

- [U-statistic](../../nonparametric-survival/u-statistics/u-statistic.md)
- [Variance of a degenerate U-statistic](../../nonparametric-survival/u-statistics/variance-degenerate-rate.md)
- [Hájek projection of a U-statistic](../../nonparametric-survival/u-statistics/hajek-projection.md)
- [Multivariate central limit theorem](../../central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Sources

- R. J. Serfling, "Approximation Theorems of Mathematical Statistics", *Wiley*, 1980, Section 5.5.2, <https://doi.org/10.1002/9780470316481>.
- G. G. Gregory, "Large sample theory for U-statistics and tests of fit", *The Annals of Statistics*, 1977, Theorem 2.1, <https://doi.org/10.1214/aos/1176343744>.
