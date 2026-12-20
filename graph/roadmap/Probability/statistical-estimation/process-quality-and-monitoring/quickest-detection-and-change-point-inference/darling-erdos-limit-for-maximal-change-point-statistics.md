# Darling–Erdős limit for maximal change-point statistics

The maximally selected standardized CUSUM statistic for a change in mean grows like $\sqrt{2\log\log n}$ and, after centring and scaling, has a Gumbel limit, which calibrates tests for an unknown change point.

**Theorem (Darling–Erdős; Csörgő–Horváth).** Let $X_1, X_2, \dots$ be i.i.d. with mean $\mu$, variance $\sigma^2 > 0$ and $\mathbb{E}|X_1|^3 < \infty$, with partial sums $S_k$. Define

$$
U_n = \max_{1 \le k < n} \frac{|S_k - \tfrac{k}{n} S_n|}{\sigma\sqrt{k(n-k)/n}}, \qquad a_n = \sqrt{2\log\log n}, \qquad b_n = 2\log\log n + \tfrac12\log\log\log n - \tfrac12\log\pi .
$$

Then for every $x \in \mathbb{R}$,

$$
\lim_{n \to \infty} \mathbb{P}\bigl(a_n U_n - b_n \le x\bigr) = \exp\bigl(-2e^{-x}\bigr).
$$

The same limit holds when $\sigma$ is replaced by an estimator $\hat\sigma_n$ with $\hat\sigma_n/\sigma - 1 = o_P(1/\log\log n)$ (mere consistency is not enough, since $a_n U_n$ has size $2\log\log n$). For independent $N(\mu_1, \sigma^2)$ observations with known $\sigma$ and a single possible change in mean, twice the log likelihood ratio statistic equals $U_n^2$, so the same limit holds for its square root.

## Expansion

The node needs: the centred partial sums $S_k - \tfrac{k}{n}S_n = \sum_{i \le k}(X_i - \bar X_n)$, which do not depend on $\mu$; the Darling–Erdős theorem for $\max_{k \le n}|S_k - k\mu|/(\sigma\sqrt k)$, obtained from the Gaussian case via a strong (Komlós–Major–Tusnády type) approximation using the third moment; the Ornstein–Uhlenbeck representation of the standardized Brownian bridge $B(t)/\sqrt{t(1-t)}$ under the time change $t = e^s/(1+e^s)$; extreme-value asymptotics for the maximum of a stationary Gaussian process over a growing interval, with the two ends of $[0,1]$ contributing independently, which explains the factor 2; and the error analysis for estimated scale, where $a_n U_n(\sigma/\hat\sigma_n - 1) = O_P(\log\log n)\cdot o_P(1/\log\log n) = o_P(1)$. The likelihood ratio identity is a direct computation of the profile likelihood over the change location.

## Depends on

- [Donsker's invariance principle](../../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)

## Proof depends on

- [Donsker's invariance principle](../../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)

## Sources

- D. A. Darling and P. Erdos, "A limit theorem for the maximum of normalized sums of independent random variables", *Duke Mathematical Journal*, 1956, Theorem 1, <https://doi.org/10.1215/s0012-7094-56-02313-4>.
- M. Csörgő and L. Horváth, "Invariance principles for changepoint problems", *Journal of Multivariate Analysis*, 1988, Section 2 (limit of the maximally selected standardized statistic), <https://doi.org/10.1016/0047-259x(88)90122-4>.
