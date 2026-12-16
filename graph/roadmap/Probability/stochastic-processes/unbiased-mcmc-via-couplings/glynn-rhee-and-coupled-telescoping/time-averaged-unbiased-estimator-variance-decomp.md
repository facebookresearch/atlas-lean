# Bias-correction decomposition and variance bound of time-averaged unbiased MCMC

The time-averaged unbiased estimator $H_{k:m}(X, Y)$ splits identically into the ordinary ergodic average $\mathrm{MCMC}_{k:m}$ plus a weighted bias-correction term $\mathrm{BC}_{k:m}$, yielding an explicit Cauchy–Schwarz upper bound on $\operatorname{Var}(H_{k:m})$ in terms of $\mathrm{MSE}_{k:m}$ and $\mathbb{E}[\mathrm{BC}_{k:m}^2]$.

Under the assumptions of the exact telescoping unbiasedness theorem, let $0 \le k \le m$ be integers and let $H_{k:m}(X, Y) = \frac{1}{m - k + 1} \sum_{\ell = k}^{m} H_\ell(X, Y)$. Then $H_{k:m}(X, Y)$ admits the exact decomposition (Jacob, O'Leary, and Atchadé 2020, §2.3, Eq. (2.1))

$$
H_{k:m}(X, Y) = \mathrm{MCMC}_{k:m} + \mathrm{BC}_{k:m},
$$

where

$$
\mathrm{MCMC}_{k:m} := \frac{1}{m - k + 1} \sum_{\ell = k}^{m} h(X_\ell), \qquad \mathrm{BC}_{k:m} := \sum_{t = k + 1}^{\tau - 1} \min\!\left(1, \frac{t - k}{m - k + 1}\right) \bigl(h(X_t) - h(Y_{t - 1})\bigr).
$$

Here $\mathrm{BC}_{k:m} = 0$ on the event $\{\tau \le k + 1\}$. Defining the ordinary MCMC mean squared error $\operatorname{MSE}_{k:m} := \mathbb{E}\bigl[(\mathrm{MCMC}_{k:m} - \pi(h))^2\bigr]$, unbiasedness of $H_{k:m}(X, Y)$ and the Cauchy–Schwarz inequality yield (Jacob, O'Leary, and Atchadé 2020, §3.1)

$$
\operatorname{Var}\bigl(H_{k:m}(X, Y)\bigr) \le \operatorname{MSE}_{k:m} + 2 \sqrt{\operatorname{MSE}_{k:m}} \sqrt{\mathbb{E}\bigl[\mathrm{BC}_{k:m}^2\bigr]} + \mathbb{E}\bigl[\mathrm{BC}_{k:m}^2\bigr].
$$

## Depends on

- [Jacob–O'Leary–Atchadé unbiased MCMC estimator](jacob-oleary-atchade-unbiased-mcmc-estimator.md)
- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](exact-telescoping-and-zero-burn-in-bias.md)

## Proof depends on

- [Jacob–O'Leary–Atchadé unbiased MCMC estimator](jacob-oleary-atchade-unbiased-mcmc-estimator.md)
- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](exact-telescoping-and-zero-burn-in-bias.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §2.3 (Eq. (2.1)) and §3.1, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
