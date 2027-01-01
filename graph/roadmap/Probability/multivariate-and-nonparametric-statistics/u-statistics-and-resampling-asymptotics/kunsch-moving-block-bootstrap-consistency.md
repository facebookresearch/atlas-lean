# Künsch's consistency of the moving block bootstrap

Resampling overlapping blocks of consecutive observations reproduces the dependence of a stationary time series well enough to estimate the variance and sampling distribution of the mean consistently.

**Theorem (Künsch).** Let $X_1, X_2, \dots$ be a strictly stationary real sequence with $\mathbb{E}|X_1|^{6+\delta} < \infty$ and strong mixing coefficients $\alpha(j)$ with $\sum_j j^2\alpha(j)^{\delta/(6+\delta)} < \infty$ for some $\delta > 0$, and long-run variance $\sigma_\infty^2 = \sum_{k \in \mathbb{Z}}\operatorname{Cov}(X_0, X_k) > 0$. For a block length $\ell = \ell_n \to \infty$ with $\ell/n \to 0$, let $k = \lfloor n/\ell \rfloor$ and let the moving block bootstrap sample $X_1^\ast, \dots, X_{k\ell}^\ast$ of size $k\ell$ be formed by concatenating $k$ blocks $(X_i, \dots, X_{i+\ell-1})$ whose starting indices $i$ are drawn independently and uniformly from $\{1, \dots, n - \ell + 1\}$ (equal blocks at different indices count separately), and let $\bar X^\ast$ be its mean. Then

$$
k\ell\operatorname{Var}^\ast(\bar X^\ast) \to \sigma_\infty^2 \quad \text{in probability}, \qquad \sup_x \Bigl| \mathbb{P}^\ast\bigl(\sqrt{k\ell}(\bar X^\ast - \mathbb{E}^\ast\bar X^\ast) \le x\bigr) - \mathbb{P}\bigl(\sqrt n(\bar X_n - \mu) \le x\bigr) \Bigr| \to 0 \ \text{ in probability}.
$$

## Expansion

The node needs: the conditional variance formula $k\ell\operatorname{Var}^\ast(\bar X^\ast) = \ell\cdot\frac{1}{n-\ell+1}\sum_i(\bar B_i - \bar B)^2$ in terms of block means $\bar B_i$; its consistency for $\sigma_\infty^2$, which is a lag-window (Bartlett-kernel) spectral estimator at frequency zero, proved by bias and variance bounds using mixing covariance inequalities and the moment condition; a conditional Lindeberg central limit theorem for the sum of $k$ i.i.d. block means; and the central limit theorem for strongly mixing sequences for the original statistic, combined by Pólya's theorem.

## Depends on

- [Bickel–Freedman bootstrap central limit theorem for the mean](../../statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-tendsto-gaussian-real.md)
- [Strong consistency of the scaled block jackknife covariance](../../statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/ae-tendsto-card-smul-jack-cov.md)

## Proof depends on

- [Bickel–Freedman bootstrap central limit theorem for the mean](../../statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-tendsto-gaussian-real.md)
- [Strong consistency of the scaled block jackknife covariance](../../statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/ae-tendsto-card-smul-jack-cov.md)

## Sources

- H. R. Kunsch, "The jackknife and the bootstrap for general stationary observations", *The Annals of Statistics*, 1989, Theorems 3.3 and 3.5, <https://doi.org/10.1214/aos/1176347265>.
