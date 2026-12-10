# Parallel unbiased MCMC confidence intervals

Averaging $R$ independent copies of the unbiased estimator $H_{k:m}(X, Y)$ eliminates the serial burn-in bottleneck of MCMC and yields exact $O(R^{-1/2})$ root-mean-square error and asymptotically valid Gaussian confidence intervals as $R \to \infty$ at fixed $(k, m)$.

Let $H_{k:m}^{(1)}, \dots, H_{k:m}^{(R)}$ ($R \ge 2$) be independent identically distributed replicates of the coupled unbiased MCMC estimator $H_{k:m}(X, Y)$ satisfying the hypotheses of the exact telescoping unbiasedness theorem, with common mean $\mathbb{E}[H_{k:m}^{(1)}] = \pi(h)$ and strictly positive finite variance $\sigma_{k:m}^2 := \operatorname{Var}(H_{k:m}^{(1)}) \in (0, \infty)$. Define the parallel sample average and sample variance

$$
\bar{H}_R := \frac{1}{R} \sum_{r = 1}^{R} H_{k:m}^{(r)}, \qquad \widehat{\sigma}_R^2 := \frac{1}{R - 1} \sum_{r = 1}^{R} \bigl(H_{k:m}^{(r)} - \bar{H}_R\bigr)^2.
$$

Then for fixed $0 \le k \le m$:

1. $\mathbb{E}[\bar{H}_R] = \pi(h)$ and $\operatorname{MSE}(\bar{H}_R) = \operatorname{Var}(\bar{H}_R) = \sigma_{k:m}^2 / R$ with zero bias for every $R \ge 1$.
2. As $R \to \infty$, $\sqrt{R}(\bar{H}_R - \pi(h)) / \widehat{\sigma}_R \xrightarrow{d} \mathcal{N}(0, 1)$, so for every $\alpha \in (0, 1)$ the interval $[\bar{H}_R - z_{1 - \alpha/2} \widehat{\sigma}_R / \sqrt{R}, \, \bar{H}_R + z_{1 - \alpha/2} \widehat{\sigma}_R / \sqrt{R}]$ has asymptotic coverage probability $1 - \alpha$.

## Depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)
- [Bias-correction decomposition and variance bound of time-averaged unbiased MCMC](../glynn-rhee-and-coupled-telescoping/time-averaged-unbiased-estimator-variance-decomp.md)
- [The Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Proof depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)
- [Finite variance and unbiasedness under polynomial meeting-time tails](finite-moments-and-variance-of-coupled-mcmc.md)
- [The Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §3.3, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
