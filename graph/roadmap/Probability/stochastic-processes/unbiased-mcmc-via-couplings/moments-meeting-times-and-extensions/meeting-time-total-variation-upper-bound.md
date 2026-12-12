# L-lag meeting-time upper bound on total-variation distance

An $L$-lag faithful coupling with geometric meeting-time tails yields an explicit, empirically estimable upper bound on the total-variation distance $\|\pi_0 P^t - \pi\|_{\mathrm{TV}}$ at every time $t \ge 0$ in terms of $\mathbb{E}[\max(0, \lceil (\tau^{(L)} - L - t)/L \rceil)]$.

Let $(X_n, Y_n)_{n \ge 0}$ be a lag-$L$ ($L \ge 1$) faithful coupling of a Markov transition kernel $P$ on $(\mathcal{X}, \mathcal{B})$ with initial distribution $\pi_0$, invariant probability measure $\pi$, and meeting time $\tau^{(L)} = \inf\{n \ge L : X_n = Y_{n - L}\}$. Suppose that $\|\pi_0 P^n - \pi\|_{\mathrm{TV}} \to 0$ as $n \to \infty$ and that $\tau^{(L)}$ has geometric tails (as in Biswas, Jacob, and Vanetti 2019, Theorem 2.5; the displayed argument after Theorem 2.5 requires only TV convergence and $\mathbb{E}[\tau^{(L)}] < \infty$). Then for every integer $t \ge 0$,

$$
\|\pi_0 P^t - \pi\|_{\mathrm{TV}} \le \mathbb{E}\!\left[\max\!\left(0, \left\lceil \frac{\tau^{(L)} - L - t}{L} \right\rceil\right)\right] = \sum_{j = 1}^{\infty} \mathbb{P}\bigl(\tau^{(L)} > t + j L\bigr).
$$

In particular, setting $L = 1$ gives $\|\pi_0 P^t - \pi\|_{\mathrm{TV}} \le \mathbb{E}[\max(0, \tau - 1 - t)]$, and averaging independent copies of $\max(0, \lceil (\tau^{(L)} - L - t)/L \rceil)$ gives an unbiased Monte Carlo estimator of a valid upper bound on $\|\pi_0 P^t - \pi\|_{\mathrm{TV}}$.

## Depends on

- [Lagged faithful coupling of Markov chains](../glynn-rhee-and-coupled-telescoping/lagged-faithful-coupling-of-markov-chains.md)
- [Markovian couplings bound total-variation mixing](../../../markov-chains/mixing-time-bounds/coupling-and-total-variation-mixing/markovian-coupling-bound.md)
- [Total variation distance between finite measures](../../../convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Lagged faithful coupling of Markov chains](../glynn-rhee-and-coupled-telescoping/lagged-faithful-coupling-of-markov-chains.md)
- [Markovian couplings bound total-variation mixing](../../../markov-chains/mixing-time-bounds/coupling-and-total-variation-mixing/markovian-coupling-bound.md)
- [Total variation distance between finite measures](../../../convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Sources

- N. Biswas, P. E. Jacob, and P. Vanetti, *Estimating convergence of Markov chains with L-lag couplings*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 7391–7401, Theorem 2.5 and Eq. (4), [NeurIPS](https://papers.nips.cc/paper/2019/hash/aec851e565646f6835e915293381e20a-Abstract.html).
