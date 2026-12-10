# Central limit theorem and parallel confidence intervals for unbiased MCMC

Averaging $R$ independent replicates of the unbiased coupled MCMC estimator $H_{k:m}$ yields an exact zero-bias estimator obeying the classical i.i.d. central limit theorem in $R$ at fixed horizon $(k, m)$, enabling embarrassingly parallel confidence intervals.

Let $H_{k:m}^{(1)}, \dots, H_{k:m}^{(R)}$ be $R \ge 1$ independent copies of the coupled unbiased MCMC estimator $H_{k:m}(X, Y)$ with fixed integers $0 \le k \le m$ under the hypotheses of the exact telescoping theorem, so that $\mathbb{E}[H_{k:m}^{(1)}] = \pi(h)$ and $\sigma_{k:m}^2 := \operatorname{Var}(H_{k:m}^{(1)}) \in (0, \infty)$. Define the parallel sample mean and empirical variance

$$
\bar{H}_R := \frac{1}{R} \sum_{r=1}^R H_{k:m}^{(r)}, \qquad \widehat{\sigma}_R^2 := \frac{1}{R - 1} \sum_{r=1}^R \bigl(H_{k:m}^{(r)} - \bar{H}_R\bigr)^2 \quad (R \ge 2).
$$

Then for every $R \ge 1$, $\mathbb{E}[\bar{H}_R] = \pi(h)$ and $\operatorname{Var}(\bar{H}_R) = \sigma_{k:m}^2 / R$. As $R \to \infty$ with $(k, m)$ fixed,

$$
\frac{\sqrt{R} \, (\bar{H}_R - \pi(h))}{\widehat{\sigma}_R} \xrightarrow{d} \mathcal{N}(0, 1),
$$

so $\bar{H}_R \pm z_{1 - \alpha/2} \, \widehat{\sigma}_R / \sqrt{R}$ is an asymptotically exact $(1 - \alpha)$ confidence interval for $\pi(h)$ without estimating the Markov-chain autocovariance series.

## Proof sketch

Since $H_{k:m}^{(1)}, \dots, H_{k:m}^{(R)}$ are i.i.d. with exact mean $\pi(h)$ and finite positive variance $\sigma_{k:m}^2$, the classical Lindeberg–Lévy central limit theorem gives $\sqrt{R}(\bar{H}_R - \pi(h)) \xrightarrow{d} \mathcal{N}(0, \sigma_{k:m}^2)$, while the strong law of large numbers yields $\widehat{\sigma}_R^2 \to \sigma_{k:m}^2$ almost surely; Slutsky's theorem completes the studentized convergence.

## Depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)
- [Bias-correction decomposition and asymptotic variance of time-averaged unbiased MCMC](../glynn-rhee-and-coupled-telescoping/time-averaged-unbiased-estimator-variance-decomp.md)
- [The Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Proof depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)
- [Finite moments and variance bounds for coupled unbiased MCMC](finite-moments-and-variance-of-coupled-mcmc.md)
- [The Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §2.2 and §3.2, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
