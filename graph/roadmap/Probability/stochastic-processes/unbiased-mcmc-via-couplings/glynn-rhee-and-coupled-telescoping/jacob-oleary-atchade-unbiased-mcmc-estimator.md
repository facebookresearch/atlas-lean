# Jacob–O'Leary–Atchadé unbiased MCMC estimator

Given a lag-$1$ faithful coupling $(X_t, Y_t)$ with meeting time $\tau$, the Jacob–O'Leary–Atchadé estimator adds a finite bias-correction sum over $t \in \{k+1, \dots, \tau - 1\}$ to $h(X_k)$, yielding an estimator of $\pi(h)$ that is unbiased under the conditions of Proposition 1.

Let $(X_t)_{t \ge 0}$ and $(Y_t)_{t \ge 0}$ be a lag-$1$ faithful coupling of a Markov transition kernel $P$ started from $\pi_0$ with almost surely finite meeting time $\tau = \inf\{t \ge 1 : X_t = Y_{t-1}\} < \infty$, and let $h : \mathcal{X} \to \mathbb{R}$ be a measurable observable. For any integer burn-in index $k \ge 0$, the **single-iteration Jacob–O'Leary–Atchadé estimator** is

$$
H_k(X, Y) := h(X_k) + \sum_{t = k + 1}^{\tau - 1} \bigl(h(X_t) - h(Y_{t - 1})\bigr),
$$

with the empty-sum convention that the correction sum equals $0$ whenever $\tau \le k + 1$. For any integers $0 \le k \le m$, the **time-averaged unbiased MCMC estimator** is

$$
H_{k:m}(X, Y) := \frac{1}{m - k + 1} \sum_{\ell = k}^{m} H_\ell(X, Y).
$$

Both $H_k(X, Y)$ and $H_{k:m}(X, Y)$ require simulating the coupled pair only up to the finite random horizon $\max(m, \tau - 1)$.

## Depends on

- [Lagged faithful coupling of Markov chains](lagged-faithful-coupling-of-markov-chains.md)
- [Glynn–Rhee randomized telescoping estimator](glynn-rhee-randomized-telescoping-estimator.md)

## Proof depends on

- [Lagged faithful coupling of Markov chains](lagged-faithful-coupling-of-markov-chains.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §2.1 and §2.3 (Eq. (2.1)), [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
