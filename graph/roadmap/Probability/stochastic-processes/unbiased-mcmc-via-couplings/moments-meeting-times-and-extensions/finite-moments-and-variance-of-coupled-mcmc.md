# Finite variance and unbiasedness under polynomial meeting-time tails

Even when the meeting time $\tau$ has only polynomial tails $\mathbb{P}(\tau > n) \le K n^{-\kappa}$, the time-averaged coupled estimator $H_{k:m}(X, Y)$ remains unbiased with finite expected computing time and finite variance provided $\kappa > 2(2/\eta + 1)$ against a uniform $(2+\eta)$-moment bound on $h(X_n)$.

Let $(X_t, Y_t)_{t \ge 0}$ be a lag-$1$ faithful coupling of a Markov transition kernel $P$ with invariant distribution $\pi$ and meeting time $\tau = \inf\{t \ge 1 : X_t = Y_{t-1}\}$, and let $h : \mathcal{X} \to \mathbb{R}$ be a measurable observable satisfying:

1. $\lim_{n \to \infty} \mathbb{E}[h(X_n)] = \pi(h)$, and there exist $\eta > 0$ and $D < \infty$ such that $\sup_{n \ge 0} \mathbb{E}[|h(X_n)|^{2 + \eta}] < D$.
2. There exist constants $K < \infty$ and $\kappa > 2(2/\eta + 1)$ such that

$$
\mathbb{P}(\tau > n) \le K \, n^{-\kappa} \qquad \text{for all } n \ge 1.
$$

Then for all integers $0 \le k \le m$, the time-averaged coupled estimator $H_{k:m}(X, Y)$ is unbiased for $\pi(h)$, has finite expected computing time ($\mathbb{E}[\tau] < \infty$), and has finite variance $\operatorname{Var}(H_{k:m}(X, Y)) < \infty$.

## Depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)

## Proof depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)

## Sources

- L. Middleton, G. Deligiannidis, A. Doucet, and P. E. Jacob, *Unbiased Markov chain Monte Carlo for intractable target distributions*, Electronic Journal of Statistics 14(2) (2020), 2842–2891, Theorem 1, [DOI:10.1214/20-EJS1736](https://doi.org/10.1214/20-EJS1736).
- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §3 (Proposition 1), [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
