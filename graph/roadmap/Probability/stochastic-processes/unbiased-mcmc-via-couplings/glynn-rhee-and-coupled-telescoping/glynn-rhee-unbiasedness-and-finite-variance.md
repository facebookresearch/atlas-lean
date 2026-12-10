# Unbiasedness and finite variance of the Glynn–Rhee estimator

Under $L^2$ tail summability against the truncation survival probabilities $\mathbb{P}(N \ge n)$, the Glynn–Rhee coupled-sum estimator is strictly unbiased for $\lim_{n\to\infty}\mathbb{E}[Y_n]$ and has explicit finite second moment.

Let $(Y_n)_{n \ge 0}$ be a sequence of square-integrable random variables converging in $L^2$ to $Y_\infty$, with $Y_{-1} = 0$ and $\Delta_n = Y_n - Y_{n-1}$. Let $N$ be a nonnegative integer-valued random variable independent of $(Y_n)_{n \ge 0}$ with $\mathbb{P}(N \ge n) > 0$ for all $n \ge 0$ and $\mathbb{P}(N < \infty) = 1$.

1. (Unbiasedness under $L^1$ domination) If $\sum_{n=0}^\infty \mathbb{E}[|\Delta_n|] < \infty$, then $Z_{\mathrm{sum}} = \sum_{n=0}^N \Delta_n / \mathbb{P}(N \ge n)$ is integrable and

$$
\mathbb{E}[Z_{\mathrm{sum}}] = \sum_{n=0}^\infty \mathbb{E}[\Delta_n] = \lim_{m \to \infty} \mathbb{E}[Y_m] = \mathbb{E}[Y_\infty].
$$

2. (Finite second moment) If

$$
\sum_{n=0}^\infty \frac{\mathbb{E}\bigl[(Y_\infty - Y_{n-1})^2\bigr]}{\mathbb{P}(N \ge n)} < \infty
$$

(with $Y_{-1} = 0$), then $Z_{\mathrm{sum}} \in L^2$, $\mathbb{E}[Z_{\mathrm{sum}}] = \mathbb{E}[Y_\infty]$, and

$$
\mathbb{E}\bigl[Z_{\mathrm{sum}}^2\bigr] = \sum_{n=0}^\infty \frac{\mathbb{E}[(Y_\infty - Y_{n-1})^2] - \mathbb{E}[(Y_\infty - Y_n)^2]}{\mathbb{P}(N \ge n)} < \infty.
$$

For the single-term estimator $Z_{\mathrm{single}}$ with $\mathbb{P}(N = n) > 0$, $\mathbb{E}[Z_{\mathrm{single}}^2] = \sum_{n=0}^\infty \mathbb{E}[\Delta_n^2] / \mathbb{P}(N = n)$.

## Proof sketch

Write $Z_{\mathrm{sum}} = \sum_{n=0}^\infty \frac{\mathbf{1}_{N \ge n}}{\mathbb{P}(N \ge n)} \Delta_n$. Since $\sum_{n=0}^\infty \mathbb{E}[|\Delta_n|] = \sum_{n=0}^\infty \mathbb{E}[|\mathbf{1}_{N \ge n} \Delta_n / \mathbb{P}(N \ge n)|] < \infty$, Fubini's theorem exchanges expectation and summation, yielding $\sum_{n=0}^\infty \mathbb{E}[\Delta_n] = \mathbb{E}[Y_\infty]$. For the second moment, expand the truncated sum $Z_m = \sum_{n=0}^{N \wedge m} \Delta_n / \mathbb{P}(N \ge n)$, apply summation by parts using $\Delta_n = (Y_\infty - Y_{n-1}) - (Y_\infty - Y_n)$, and pass to $m \to \infty$.

## Depends on

- [Glynn–Rhee randomized telescoping estimator](glynn-rhee-randomized-telescoping-estimator.md)
- [The Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Proof depends on

- [Glynn–Rhee randomized telescoping estimator](glynn-rhee-randomized-telescoping-estimator.md)
- [The Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)
- [Importance sampling is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-is-estimate.md)

## Sources

- C.-H. Rhee and P. W. Glynn, *Unbiased estimation with square root convergence for SDE models*, Operations Research 63(5) (2015), 1026–1043, Theorem 1, [DOI:10.1287/opre.2015.1404](https://doi.org/10.1287/opre.2015.1404).
- P. W. Glynn and C.-H. Rhee, *Exact estimation for Markov chain equilibrium expectations*, Journal of Applied Probability 51A (2014), 377–389, Theorem 1, [DOI:10.1239/jap/1417528487](https://doi.org/10.1239/jap/1417528487).
