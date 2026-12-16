# Exact telescoping and zero burn-in bias of coupled unbiased MCMC

Under uniform $(2+\eta)$-moment bounds and geometric (or sufficiently fast polynomial) meeting-time tails, the coupled estimator $H_k(X, Y)$ telescopes in expectation to $\lim_{m \to \infty} \mathbb{E}[h(X_m)] = \pi(h)$ with exact zero burn-in bias for every $k \ge 0$.

Let $(X_t, Y_t)_{t \ge 0}$ be a lag-$1$ faithful coupling of a Markov transition kernel $P$ on $(\mathcal{X}, \mathcal{B})$ with invariant probability measure $\pi$, initial distribution $\pi_0$, and meeting time $\tau = \inf\{t \ge 1 : X_t = Y_{t-1}\}$. Let $h : \mathcal{X} \to \mathbb{R}$ be a measurable observable satisfying:

1. (Asymptotic unbiasedness and uniform moment bound) $\lim_{m \to \infty} \mathbb{E}[h(X_m)] = \pi(h)$, and there exist constants $\eta > 0$ and $D < \infty$ such that $\sup_{t \ge 0} \mathbb{E}[|h(X_t)|^{2 + \eta}] \le D$.
2. (Faithfulness) $X_t = Y_{t - 1}$ almost surely for all $t \ge \tau$.
3. (Meeting-time tail) There exist constants $C < \infty$ and $\delta \in (0, 1)$ such that $\mathbb{P}(\tau > t) \le C \delta^t$ for all $t \ge 0$ (Middleton, Deligiannidis, Doucet, and Jacob 2020, Theorem 1: the same conclusions hold when $\mathbb{P}(\tau > n) \le K n^{-\kappa}$ for some $K < \infty$ and $\kappa > 2(2/\eta + 1)$).

Then for every burn-in index $k \ge 0$ (including $k = 0$), the estimator $H_k(X, Y) = h(X_k) + \sum_{t=k+1}^{\tau - 1} (h(X_t) - h(Y_{t-1}))$ terminates in finite time almost surely, satisfies $\mathbb{E}[H_k(X, Y)^2] < \infty$, and obeys the exact zero-bias identity

$$
\mathbb{E}\bigl[H_k(X, Y)\bigr] = \lim_{m \to \infty} \mathbb{E}\bigl[h(X_m)\bigr] = \pi(h).
$$

By linearity of expectation, $\mathbb{E}[H_{k:m}(X, Y)] = \pi(h)$ for all integers $0 \le k \le m$.

## Depends on

- [Jacob–O'Leary–Atchadé unbiased MCMC estimator](jacob-oleary-atchade-unbiased-mcmc-estimator.md)
- [Unbiasedness and finite variance of the Glynn–Rhee estimator](glynn-rhee-unbiasedness-and-finite-variance.md)

## Proof depends on

- [Jacob–O'Leary–Atchadé unbiased MCMC estimator](jacob-oleary-atchade-unbiased-mcmc-estimator.md)
- [Lagged faithful coupling of Markov chains](lagged-faithful-coupling-of-markov-chains.md)
- [Unbiasedness and finite variance of the Glynn–Rhee estimator](glynn-rhee-unbiasedness-and-finite-variance.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §2.1 and §3 (Proposition 1), [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
- L. Middleton, G. Deligiannidis, A. Doucet, and P. E. Jacob, *Unbiased Markov chain Monte Carlo for intractable target distributions*, Electronic Journal of Statistics 14(2) (2020), 2842–2891, Theorem 1, [DOI:10.1214/20-EJS1736](https://doi.org/10.1214/20-EJS1736).
- P. W. Glynn and C.-H. Rhee, *Exact estimation for Markov chain equilibrium expectations*, Journal of Applied Probability 51A (2014), 377–389, §2, [DOI:10.1239/jap/1417528487](https://doi.org/10.1239/jap/1417528487).
