# Bickel–Rosenblatt maximal deviation of kernel density estimators

The maximal standardized deviation of a kernel density estimator with a smooth kernel, centred at $\sqrt{2\log(1/h)}$ plus a kernel-dependent correction and rescaled, converges to a Gumbel law, which yields asymptotic simultaneous confidence bands for its mean, and for the density once the bias is controlled.

**Theorem (Bickel–Rosenblatt, smooth kernels).** Let $X_1, X_2, \dots$ be i.i.d. with density $f$ that is bounded away from zero on $[0, 1]$ and has a bounded derivative on a neighbourhood of $[0,1]$. Let $K$ be a symmetric, continuously differentiable kernel with compact support and $\int K = 1$, let $\lambda(K) = \int K^2$, $\lambda_2 = \int (K')^2/\int K^2$, and let $h = n^{-\delta}$ with $\tfrac15 < \delta < \tfrac12$. With $\hat f_n$ the kernel density estimator,

$$
M_n = \sup_{0 \le t \le 1} \frac{\sqrt{n h}\,\bigl|\hat f_n(t) - \mathbb{E}\hat f_n(t)\bigr|}{\sqrt{f(t)\lambda(K)}}, \qquad \ell_n = \sqrt{2\log(1/h)} = \sqrt{2\delta\log n}, \qquad d_n = \ell_n + \frac{1}{\ell_n}\log\frac{\sqrt{\lambda_2}}{2\pi},
$$

one has for every $x \in \mathbb{R}$

$$
\lim_{n \to \infty}\mathbb{P}\bigl(\ell_n\,(M_n - d_n) \le x\bigr) = \exp\bigl(-2e^{-x}\bigr).
$$

## Expansion

The node needs: a strong approximation of the uniform empirical process by Brownian bridges, reducing $\sqrt{nh}\,(\hat f_n - \mathbb{E}\hat f_n)$ to the Gaussian process $h^{-1/2}\int K((t - s)/h)\, dW(F(s))$ up to negligible errors (this is where $\delta > 1/5$ and the derivative of $f$ are used); removal of the variable variance $f(t)$ and of the bridge correction; reduction to the stationary Gaussian process $Y(u) = \lambda(K)^{-1/2}\int K(u - s)\, dW(s)$ on $[0, h^{-1}]$, whose correlation satisfies $1 - r(u) \sim \lambda_2 u^2/2$ for a smooth kernel; and the Rice-formula extreme-value theorem: the upcrossing intensity of level $z$ is $\sqrt{\lambda_2}\,e^{-z^2/2}/(2\pi)$, with no extra power of $z$, so $\mathbb{P}(\sup_{[0,h^{-1}]}|Y| \le z) \approx \exp(-2h^{-1}\sqrt{\lambda_2}e^{-z^2/2}/(2\pi))$, which gives the centring $d_n$. Kernels with jumps have $1 - r(u)$ linear in $u$ and need a different (log-log corrected) norming, not covered here.

## Depends on

- [Kernel density estimator](../../nonparametric-survival/kernel-bias/kernel-density-estimation/kde.md)

## Proof depends on

- [Kernel density estimator](../../nonparametric-survival/kernel-bias/kernel-density-estimation/kde.md)
- [Donsker's invariance principle](../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)

## Sources

- P. J. Bickel and M. Rosenblatt, "On some global measures of the deviations of density function estimates", *The Annals of Statistics*, 1973, Theorem 3.1, <https://doi.org/10.1214/aos/1176342558>.
