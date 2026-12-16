# Lagged faithful coupling of Markov chains

A lagged faithful coupling pairs two copies $(X_t)_{t \ge 0}$ and $(Y_t)_{t \ge 0}$ of a Markov kernel $P$ at lag $L \ge 1$ so that both marginals evolve identically under $P$ and remain equal forever after their random meeting time $\tau^{(L)}$.

Let $(\mathcal{X}, \mathcal{B})$ be a Polish measurable space (so the diagonal $\mathcal{D} := \{(x, x) : x \in \mathcal{X}\}$ is measurable), let $P$ be a Markov transition kernel on $(\mathcal{X}, \mathcal{B})$, let $\pi_0$ be an initial probability measure, and fix an integer lag $L \ge 1$ (canonically $L = 1$). Let $\bar{P}$ be a Markov transition kernel on $(\mathcal{X} \times \mathcal{X}, \mathcal{B} \otimes \mathcal{B})$ that is a coupling of $P$ with itself: $\bar{P}((x, y), A \times \mathcal{X}) = P(x, A)$ and $\bar{P}((x, y), \mathcal{X} \times B) = P(y, B)$ for all $x, y \in \mathcal{X}$ and $A, B \in \mathcal{B}$.

Construct the **lag-$L$ coupled chain** by sampling $X_0 \sim \pi_0$, advancing $X_1, \dots, X_L$ marginally via $P$ independently of $Y_0 \sim \pi_0$ (or from a joint coupling $\bar{\pi}_0$ with marginals $\pi_0$), and thereafter drawing $(X_{t+1}, Y_{t+1-L}) \sim \bar{P}((X_t, Y_{t-L}), \cdot)$ for all $t \ge L$. The coupling is **faithful** (diagonal-absorbing) if $\bar{P}((x, x), \mathcal{D}) = 1$ for every $x \in \mathcal{X}$. Its **meeting time** is the random index

$$
\tau^{(L)} := \inf\bigl\{t \ge L : X_t = Y_{t - L}\bigr\} \in \{L, L+1, \dots, \infty\},
$$

with $\tau := \tau^{(1)}$ when $L = 1$. Faithfulness guarantees that $X_t = Y_{t - L}$ almost surely for every $t \ge \tau^{(L)}$ while preserving exact marginal laws $X_t \stackrel{d}{=} Y_t \sim \pi_0 P^t$ for all $t \ge 0$.

## Depends on

- [Markov chain construction](../../../markov-chains/construction-of-markov-chains/markov-chain-construction.md)
- [Coupling of two measures](../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)
- [Markov chain coupling](../../../markov-chains/mixing-time-bounds/coupling-and-total-variation-mixing/markovian-coupling-bound.md)

## Proof depends on

- [Markov chain construction](../../../markov-chains/construction-of-markov-chains/markov-chain-construction.md)
- [Markov property](../../../markov-chains/markov-and-strong-markov-properties/markov-property-full.md)
- [Coupling of two measures](../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)
- [Markov chain coupling](../../../markov-chains/mixing-time-bounds/coupling-and-total-variation-mixing/markovian-coupling-bound.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §2.1 and §3.2, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
- N. Biswas, P. E. Jacob, and P. Vanetti, *Estimating convergence of Markov chains with L-lag couplings*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 7391–7401, §2.1, [NeurIPS](https://papers.nips.cc/paper/2019/hash/aec851e565646f6835e915293381e20a-Abstract.html).
