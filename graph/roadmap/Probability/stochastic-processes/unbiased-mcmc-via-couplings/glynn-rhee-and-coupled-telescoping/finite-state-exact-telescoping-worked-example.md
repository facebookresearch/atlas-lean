# Closed-form telescoping verification on a two-state ergodic Markov chain

On a two-state ergodic chain with maximal lag-$1$ coupling, the meeting time $\tau$ has an atom at $1$ and an exact shifted geometric tail, and the coupled bias correction cancels the burn-in bias $\frac{p}{p+q}(1-p-q)^k$ identically for every $k \ge 0$.

Let $\mathcal{X} = \{0, 1\}$ and let $P$ be the two-state transition matrix

$$
P = \begin{pmatrix} 1 - p & p \\ q & 1 - q \end{pmatrix}
$$

with $p, q \in (0, 1)$ and $r := 1 - p - q \in (0, 1)$, so its unique stationary distribution is $\pi(0) = \frac{q}{p+q}$, $\pi(1) = \frac{p}{p+q}$. Let $h(x) = x$, so $\pi(h) = \frac{p}{p+q}$. Initialize a lag-$1$ faithful maximal coupling at $X_0 = Y_0 = 0$ with $X_1 \sim P(0, \cdot)$, where from $(1, 0)$ the maximal one-step coupling of $P(1, \cdot)$ and $P(0, \cdot)$ coalesces with probability $1 - \|P(1,\cdot) - P(0,\cdot)\|_{\mathrm{TV}} = p + q = 1 - r$ and stays at $(1, 0)$ with probability $r$.

Then the meeting time $\tau = \inf\{t \ge 1 : X_t = Y_{t-1}\}$ satisfies $\mathbb{P}(\tau = 1) = 1 - p$ and $\mathbb{P}(\tau = t) = p (1 - r) r^{t-2}$ for all $t \ge 2$, and for every burn-in index $k \ge 0$,

$$
\mathbb{E}[h(X_k)] = \frac{p}{p+q}(1 - r^k), \qquad \mathbb{E}\left[\sum_{t=k+1}^{\tau - 1} \bigl(h(X_t) - h(Y_{t-1})\bigr)\right] = \frac{p}{p+q} r^k,
$$

so $\mathbb{E}[H_k(X, Y)] = \frac{p}{p+q} = \pi(h)$ exactly with zero burn-in bias for every $k \ge 0$.

## Proof sketch

On $\{\tau = t\}$ with $t \ge 2$, the pair visits $(X_s, Y_{s-1}) = (1, 0)$ for every $1 \le s \le t - 1$, so $h(X_s) - h(Y_{s-1}) = 1$ for all $s < \tau$ and $0$ thereafter. Hence the bias-correction sum equals $\max(\tau - 1 - k, 0)$. Summing over $t \ge k + 2$ gives $\sum_{j=1}^\infty j \cdot p (1 - r) r^{k + j - 1} = p(1 - r) r^k / (1 - r)^2 = \frac{p}{p+q} r^k$, which cancels the exact marginal bias $-\frac{p}{p+q} r^k$ of $P^k(0, 1) = \frac{p}{p+q}(1 - r^k)$.

## Depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](exact-telescoping-and-zero-burn-in-bias.md)
- [Maximal couplings realize statistical distance](../../../foundations/statistical-distance-and-couplings/maximal-coupling-theorem.md)
- [The convergence theorem](../../../markov-chains/convergence-theorem-for-finite-markov-chains/exists-tv-dist-pow-le.md)

## Proof depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](exact-telescoping-and-zero-burn-in-bias.md)
- [Maximal couplings realize statistical distance](../../../foundations/statistical-distance-and-couplings/maximal-coupling-theorem.md)
- [The convergence theorem](../../../markov-chains/convergence-theorem-for-finite-markov-chains/exists-tv-dist-pow-le.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §2.1 and §3.1, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
- P. W. Glynn and C.-H. Rhee, *Exact estimation for Markov chain equilibrium expectations*, Journal of Applied Probability 51A (2014), 377–389, §2, [DOI:10.1239/jap/1417528487](https://doi.org/10.1239/jap/1417528487).
