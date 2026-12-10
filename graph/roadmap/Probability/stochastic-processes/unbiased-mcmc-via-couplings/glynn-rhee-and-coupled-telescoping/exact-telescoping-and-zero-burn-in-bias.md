# Exact telescoping and zero burn-in bias of coupled unbiased MCMC

For faithfully coupled chains $(X_t, Y_{t-1})$ with uniform $(2+\eta)$-moment bounds on $h(X_t)$ and geometric meeting-time tails, the estimator $H_k(X, Y)$ telescopes exactly to $\mathbb{E}[H_k(X, Y)] = \lim_{m\to\infty} \mathbb{E}[h(X_m)] = \pi(h)$ with zero burn-in bias.

Let $(X_t)_{t \ge 0}$ and $(Y_t)_{t \ge 0}$ be lag-$1$ faithfully coupled Markov chains with kernel $P$, invariant probability measure $\pi$, initial law $\pi_0$, and meeting time $\tau = \inf\{t \ge 1 : X_t = Y_{t-1}\}$ satisfying $X_t = Y_{t-1}$ almost surely for all $t \ge \tau$. Let $h : \mathcal{X} \to \mathbb{R}$ be measurable and assume:

1. (Asymptotic unbiasedness of the marginal chain) $\lim_{m \to \infty} \mathbb{E}[h(X_m)] = \pi(h)$ with $\pi(|h|) < \infty$.
2. (Uniform moment bound) There exist $\eta > 0$ and $D < \infty$ such that $\sup_{t \ge 0} \mathbb{E}[|h(X_t)|^{2 + \eta}] \le D$.
3. (Meeting-time tail) There exist constants $C < \infty$ and $\delta \in (0, 1)$ such that $\mathbb{P}(\tau > t) \le C \delta^t$ for all $t \ge 0$ (more generally, $\sum_{t=1}^\infty \mathbb{P}(\tau > t)^{\eta / (2(2 + \eta))} < \infty$ suffices for $L^2$ convergence).

Then for every burn-in index $k \ge 0$ (including $k = 0$), the estimator $H_k(X, Y) = h(X_k) + \sum_{t=k+1}^{\tau - 1} (h(X_t) - h(Y_{t-1}))$ terminates in finite time almost surely, satisfies $\mathbb{E}[H_k(X, Y)^2] < \infty$, and obeys the exact zero-bias identity

$$
\mathbb{E}\bigl[H_k(X, Y)\bigr] = \lim_{m \to \infty} \mathbb{E}\bigl[h(X_m)\bigr] = \pi(h).
$$

By linearity of expectation, $\mathbb{E}[H_{k:m}(X, Y)] = \pi(h)$ for all integers $0 \le k \le m$.

## Proof sketch

Define the truncated partial sum $H_k^{(m)} := h(X_k) + \sum_{t=k+1}^m (h(X_t) - h(Y_{t-1}))$ for $m \ge k$. Because $X_t \stackrel{d}{=} Y_t$ for all $t \ge 0$, every intermediate term cancels in expectation:

$$
\mathbb{E}\bigl[H_k^{(m)}\bigr] = \mathbb{E}[h(X_k)] + \sum_{t=k+1}^m \bigl(\mathbb{E}[h(X_t)] - \mathbb{E}[h(X_{t-1})]\bigr) = \mathbb{E}[h(X_m)].
$$

By faithfulness, $h(X_t) - h(Y_{t-1}) = 0$ on $\{\tau \le t\}$, so $H_k^{(m)} \to H_k(X, Y)$ almost surely as $m \to \infty$. Writing $\Delta_t = (h(X_t) - h(Y_{t-1})) \mathbf{1}_{\tau > t}$, Hölder's inequality with exponents $(2+\eta)/2$ and $(2+\eta)/\eta$ gives $\|\Delta_t\|_{L^2} \le 2 D^{1/(2+\eta)} \mathbb{P}(\tau > t)^{\eta / (2(2+\eta))}$, which is summable over $t \ge k+1$. Hence $H_k^{(m)} \to H_k(X, Y)$ in $L^2$ (and in $L^1$), giving $\mathbb{E}[H_k(X, Y)] = \lim_{m \to \infty} \mathbb{E}[H_k^{(m)}] = \lim_{m \to \infty} \mathbb{E}[h(X_m)] = \pi(h)$.

## Depends on

- [Jacob–O'Leary–Atchadé unbiased MCMC estimator](jacob-oleary-atchade-unbiased-mcmc-estimator.md)
- [Unbiasedness and finite variance of the Glynn–Rhee estimator](glynn-rhee-unbiasedness-and-finite-variance.md)

## Proof depends on

- [Jacob–O'Leary–Atchadé unbiased MCMC estimator](jacob-oleary-atchade-unbiased-mcmc-estimator.md)
- [Lagged faithful coupling of Markov chains](lagged-faithful-coupling-of-markov-chains.md)
- [Unbiasedness and finite variance of the Glynn–Rhee estimator](glynn-rhee-unbiasedness-and-finite-variance.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §2.1 and §3.1 (Proposition 1), [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
- P. W. Glynn and C.-H. Rhee, *Exact estimation for Markov chain equilibrium expectations*, Journal of Applied Probability 51A (2014), 377–389, §2, [DOI:10.1239/jap/1417528487](https://doi.org/10.1239/jap/1417528487).
