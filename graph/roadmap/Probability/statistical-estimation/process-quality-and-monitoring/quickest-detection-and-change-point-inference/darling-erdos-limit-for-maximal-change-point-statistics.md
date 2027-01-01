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

The remaining steps are:

- Identify $S_k-\tfrac{k}{n}S_n$ with $\sum_{i\le k}(X_i-\bar X_n)$ and make explicit why subtracting $\mu$ from every observation leaves it unchanged.
- For the Gaussian bridge approach, establish the extreme-value limit for the absolute maximum of the stationary Ornstein–Uhlenbeck process over a growing interval at the moving threshold $(b_n+x)/a_n$, including the comparison with the discrete observation grid.
- Control the error from estimating the scale: $a_n U_n(\sigma/\hat\sigma_n - 1) = O_P(\log\log n)\cdot o_P(1/\log\log n) = o_P(1)$, and distinguish this rate from mere consistency.

## Depends on

- [Donsker's invariance principle](../../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)

## Proof depends on

- [Donsker's invariance principle](../../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)
- [Strong Brownian approximation with a third moment](strong-brownian-approximation-third-moment.md)
- [Darling–Erdős limit for absolute partial sums](darling-erdos-absolute-partial-sums.md)
- [Gumbel limits for the two end blocks](gumbel-limits-for-end-blocks.md)
- [Reduction of the two CUSUM half-maxima to end blocks](cusum-half-maxima-and-end-blocks.md)
- [The standardized Brownian bridge in log-odds time](standardized-bridge-in-log-odds-time.md)
- [Profile likelihood ratio for a Gaussian mean change](gaussian-mean-change-profile-likelihood.md)

## Sources

- D. A. Darling and P. Erdos, "A limit theorem for the maximum of normalized sums of independent random variables", *Duke Mathematical Journal*, 1956, Theorem 1, <https://doi.org/10.1215/s0012-7094-56-02313-4>.
- M. Csörgő and L. Horváth, "Invariance principles for changepoint problems", *Journal of Multivariate Analysis*, 1988, Section 2 (limit of the maximally selected standardized statistic), <https://doi.org/10.1016/0047-259x(88)90122-4>.
- H. Dehling, K. Vuk and M. Wendler, *Change-point detection based on weighted two-sample U-statistics*, Electronic Journal of Statistics 16 (2022), 862–891, [arXiv:2003.12573v3](https://arxiv.org/abs/2003.12573v3), (5), Theorems 3–4 and §§5.3–5.4, pp. 866, 869, 880–887 (known-scale limit and the two end blocks, using centered i.i.d. inputs for the partial sums).
- I. Berkes, W. Liu and W. B. Wu, *Komlós–Major–Tusnády approximation under dependence*, Annals of Probability 42 (2014), 794–817, [arXiv:1402.6517v1](https://arxiv.org/abs/1402.6517v1), reprint pp. 1, 5–6, (1.1), (2.7) and Corollary 2.1(iii) (strong approximation).
- R. Chicheportiche and J.-P. Bouchaud, *Weighted Kolmogorov-Smirnov test: Accounting for the tails*, Physical Review E 86 (2012), 041115, [arXiv:1207.7308v2](https://arxiv.org/abs/1207.7308v2), §III, pp. 2–3, (3)–(5) (bridge time change).
- M. Csörgő, B. Szyszkowicz and Q. Wang, [*Change in the Mean in the Domain of Attraction of the Normal Law*](https://www.ajs.or.at/index.php/ajs/article/view/vol35%2C%20no2%263%20-%201), Austrian Journal of Statistics 35 (2006), 93–103, §2, (5)–(7), pp. 97–98 (Gaussian likelihood ratio with known variance).
