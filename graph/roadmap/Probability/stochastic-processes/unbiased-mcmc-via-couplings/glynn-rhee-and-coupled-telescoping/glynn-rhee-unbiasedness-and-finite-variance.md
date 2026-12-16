# Unbiasedness and finite variance of the Glynn–Rhee estimator

Under an $L^2$ tail-decay condition pairing the approximation error $\|Y_n - Y\|_{L^2}$ with the truncation tail $\mathbb{P}(N \ge n)$, the Glynn–Rhee coupled-sum and single-term estimators are exactly unbiased for $\mathbb{E}[Y]$ and have explicit finite second moments.

Let $(Y_n)_{n \ge 0}$ be a sequence of square-integrable random variables converging in $L^2$ to $Y$ with $\mathbb{E}[Y] = \alpha$, set $Y_{-1} := 0$ and $\Delta_n := Y_n - Y_{n-1}$, and let $N$ be an independent $\mathbb{N}$-valued random variable with $\mathbb{P}(N \ge n) > 0$ for all $n \ge 0$.

1. (Coupled-sum estimator) Suppose

$$
\sum_{n=1}^{\infty} \frac{\mathbb{E}\bigl[(Y_{n-1} - Y)^2\bigr]}{\mathbb{P}(N \ge n)} < \infty.
$$

Then $Z_{\mathrm{sum}} = \sum_{n=0}^{N} \Delta_n / \mathbb{P}(N \ge n)$ is square-integrable, satisfies $\mathbb{E}[Z_{\mathrm{sum}}] = \mathbb{E}[Y] = \alpha$, and has exact second moment

$$
\mathbb{E}\bigl[Z_{\mathrm{sum}}^2\bigr] = \sum_{n=0}^{\infty} \frac{\mathbb{E}\bigl[(Y - Y_{n-1})^2\bigr] - \mathbb{E}\bigl[(Y - Y_n)^2\bigr]}{\mathbb{P}(N \ge n)} < \infty.
$$

2. (Single-term estimator) If $\mathbb{P}(N = n) > 0$ for all $n \ge 0$ and $\sum_{n=0}^{\infty} \mathbb{E}[\Delta_n^2] / \mathbb{P}(N = n) < \infty$, then $Z_{\mathrm{single}} = \Delta_N / p_N$ (with $p_n := \mathbb{P}(N = n)$) satisfies $\mathbb{E}[Z_{\mathrm{single}}] = \alpha$ and $\mathbb{E}[Z_{\mathrm{single}}^2] = \sum_{n=0}^{\infty} \mathbb{E}[\Delta_n^2] / p_n < \infty$.

## Depends on

- [Glynn–Rhee randomized telescoping estimator](glynn-rhee-randomized-telescoping-estimator.md)

## Proof depends on

- [Glynn–Rhee randomized telescoping estimator](glynn-rhee-randomized-telescoping-estimator.md)

## Sources

- C.-H. Rhee and P. W. Glynn, *Unbiased estimation with square root convergence for SDE models*, Operations Research 63(5) (2015), 1026–1043, §2 (Theorem 1 and discussion after Eq. (10)), [DOI:10.1287/opre.2015.1404](https://doi.org/10.1287/opre.2015.1404).
- P. W. Glynn and C.-H. Rhee, *Exact estimation for Markov chain equilibrium expectations*, Journal of Applied Probability 51A (2014), 377–389, §2 (Eqs. (2.1)–(2.2)), [DOI:10.1239/jap/1417528487](https://doi.org/10.1239/jap/1417528487).
