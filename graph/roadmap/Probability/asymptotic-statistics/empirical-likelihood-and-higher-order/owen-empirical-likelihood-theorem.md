# Owen's empirical likelihood theorem

Profiling a nonparametric likelihood over weights on the observed data gives a ratio for the mean whose negative twice logarithm is asymptotically chi-square, so empirical likelihood regions are calibrated like parametric ones without estimating a variance.

**Theorem (Owen).** Let $d \ge 1$ and let $X_1, X_2, \dots$ be i.i.d. random vectors in $\mathbb{R}^d$ with mean $\mu_0$ and finite covariance matrix $\Sigma$ of rank $d$. For $\mu \in \mathbb{R}^d$ define the empirical likelihood ratio

$$
\mathcal{R}_n(\mu) = \max\Bigl\{ \prod_{i=1}^n n w_i \ :\ w_i \ge 0,\ \sum_{i=1}^n w_i = 1,\ \sum_{i=1}^n w_i X_i = \mu \Bigr\},
$$

with $\mathcal{R}_n(\mu) = 0$ when $\mu$ is not in the convex hull of $X_1, \dots, X_n$, and the convention $-2\log 0 = +\infty$. Then

$$
-2 \log \mathcal{R}_n(\mu_0) \rightsquigarrow \chi^2_d
$$

in the extended real line, the limit being finite almost surely; consequently, for $0 < \alpha < 1$, the region $\{\mu : -2\log\mathcal{R}_n(\mu) \le \chi^2_{d, 1-\alpha}\}$, which is convex, has coverage probability tending to $1 - \alpha$.

## Expansion

The node needs the dual representation $w_i = n^{-1}(1 + \lambda^\top(X_i - \mu))^{-1}$ with $\lambda$ solving $\sum_i (X_i - \mu)/(1 + \lambda^\top(X_i - \mu)) = 0$ when $\mu$ is interior to the convex hull; the fact that $\mu_0$ lies in the interior of the convex hull with probability tending to one (full-rank covariance); the bound $\max_i \|X_i\| = o_P(\sqrt n)$ from finite second moments; the resulting $\lambda = O_P(n^{-1/2})$ and $\lambda = S^{-1}(\bar X - \mu_0) + o_P(n^{-1/2})$ with $S$ the sample covariance; and a Taylor expansion of $\log(1+x)$ giving $-2\log\mathcal{R}_n(\mu_0) = n (\bar X - \mu_0)^\top S^{-1} (\bar X - \mu_0) + o_P(1)$, which is asymptotically $\chi^2_d$ by the multivariate central limit theorem. The analogy with Wilks' theorem is only an analogy; the parametric theorem is not used.

## Depends on

None.

## Proof depends on

- [Multivariate central limit theorem](../../central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Sources

- A. B. Owen, "Empirical likelihood ratio confidence intervals for a single functional", *Biometrika*, 1988, Theorem 1, <https://doi.org/10.1093/biomet/75.2.237>.
- A. B. Owen, "Empirical likelihood ratio confidence regions", *The Annals of Statistics*, 1990, Theorem 1, <https://doi.org/10.1214/aos/1176347494>.
