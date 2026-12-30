# Bartlett's formula for sample autocorrelations

Sample autocorrelations of a nondegenerate linear process with finite fourth moments are jointly asymptotically normal, with an explicit covariance matrix given by Bartlett's formula in terms of the true autocorrelations.

**Theorem (Bartlett's formula).** Let $X_t = \mu + \sum_{j=-\infty}^{\infty} \psi_j Z_{t-j}$ with $(Z_t)$ i.i.d., mean zero, variance $\sigma^2 > 0$, $\mathbb{E}Z_t^4 < \infty$, $\sum_j |\psi_j| < \infty$ and $\psi_j \ne 0$ for at least one $j$, so that $\gamma(0) > 0$. Let $\hat\gamma(h) = n^{-1}\sum_{t=1}^{n-h}(X_{t+h} - \bar X_n)(X_t - \bar X_n)$ for $0 \le h < n$, $\rho(h) = \gamma(h)/\gamma(0)$, and $\hat\rho(h) = \hat\gamma(h)/\hat\gamma(0)$ when $\hat\gamma(0) > 0$, with $\hat\rho(h) = 0$ otherwise. Then for every $h \ge 1$,

$$
\sqrt{n}\,\bigl(\hat\rho(1) - \rho(1), \dots, \hat\rho(h) - \rho(h)\bigr)^\top \rightsquigarrow N_h(0, W),
$$

where

$$
w_{ij} = \sum_{k=1}^{\infty} \bigl(\rho(k+i) + \rho(k-i) - 2\rho(i)\rho(k)\bigr)\bigl(\rho(k+j) + \rho(k-j) - 2\rho(j)\rho(k)\bigr).
$$

In particular, for i.i.d. observations ($\psi_0 \ne 0$ and $\psi_j = 0$ for $j \ne 0$), $W = I_h$.

## Expansion

It remains to establish joint asymptotic normality of $\sqrt n(\hat\gamma(j)-\gamma(j))_{j=0}^h$:
control the error from estimating the mean, identify the limiting covariances for finite
truncations (including projections with zero limiting variance), and bound the truncation
error as the cutoff tends to infinity. The covariance calculation must isolate the
fourth-cumulant term and verify its cancellation under the Jacobian of the autocorrelation
map, leaving the stated matrix $W$.

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Independence of disjoint blocks of independent σ-fields](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [Central limit theorem for stationary $m$-dependent sequences](stationary-m-dependent-clt.md)
- [Long-run variance of a stationary sample mean](stationary-sample-mean-variance-limit.md)
- [Chebyshev consistency](../../../convergence-of-measures/tendsto-in-measure-of-integral-eq-of-eva.md)
- [Weak convergence by successive approximation](weak-convergence-by-successive-approximation.md)
- [Scalar projections of a multivariate Gaussian](../../../central-limit-theorems/multivariate-central-limit-theorem/has-law-inner-multivariate-gaussian.md)
- [Cramér–Wold device](../../../convergence-of-measures/cramer-wold-theorem/cramer-wold-device.md)
- [Converging together in a pseudo-emetric space](../../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/tendsto-in-distribution-of-eventually-ed.md)
- [Consistency from a scaled limit in distribution](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/tendsto-in-measure-of-smul-sub.md)
- [Delta method](../../../convergence-of-measures/slutsky-s-theorem-and-the-delta-method/delta-method.md)

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 7.2.1, <https://doi.org/10.1007/978-1-4419-0320-4>.
- M. S. Bartlett, "On the theoretical specification and sampling properties of autocorrelated time-series", *Supplement to the Journal of the Royal Statistical Society*, 1946, Section 3, <https://doi.org/10.2307/2983611>.
