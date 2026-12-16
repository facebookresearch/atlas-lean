# Glynn–Rhee randomized telescoping estimator

The Glynn–Rhee randomized truncation scheme turns a sequence of biased approximations $(Y_n)_{n \ge 0}$ converging to a limit $\alpha$ into a finite-time estimator that is unbiased for $\alpha$ under the integrability and tail conditions of the Glynn–Rhee unbiasedness theorem.

Let $(Y_n)_{n \ge 0}$ be a sequence of integrable real-valued random variables converging to an unknown target expectation $\alpha \in \mathbb{R}$, with convention $Y_{-1} := 0$ and increments $\Delta_n := Y_n - Y_{n-1}$ for $n \ge 0$. Let $N$ be an $\mathbb{N}$-valued random truncation index independent of $(Y_n)_{n \ge 0}$ satisfying $\mathbb{P}(N \ge n) > 0$ for every $n \ge 0$. The **Glynn–Rhee coupled-sum estimator** (credited to McLeish (2011) in Rhee and Glynn (2015, §2)) is

$$
Z_{\mathrm{sum}} := \sum_{n=0}^{N} \frac{\Delta_n}{\mathbb{P}(N \ge n)} = \sum_{n=0}^{\infty} \frac{\Delta_n \, \mathbf{1}_{N \ge n}}{\mathbb{P}(N \ge n)}.
$$

When $p_n := \mathbb{P}(N = n) > 0$ for all $n \ge 0$, the **Glynn–Rhee single-term estimator** is $Z_{\mathrm{single}} := \Delta_N / p_N$ (that is, $\Delta_n / p_n$ on the event $\{N = n\}$). Because $N$ is $\mathbb{N}$-valued (finite almost surely), both estimators evaluate only finitely many terms of $(Y_n)$ on every realization.

## Depends on

- [Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Proof depends on

- [Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Sources

- P. W. Glynn and C.-H. Rhee, *Exact estimation for Markov chain equilibrium expectations*, Journal of Applied Probability 51A (2014), 377–389, §2, [DOI:10.1239/jap/1417528487](https://doi.org/10.1239/jap/1417528487).
- C.-H. Rhee and P. W. Glynn, *Unbiased estimation with square root convergence for SDE models*, Operations Research 63(5) (2015), 1026–1043, §2, [DOI:10.1287/opre.2015.1404](https://doi.org/10.1287/opre.2015.1404).
