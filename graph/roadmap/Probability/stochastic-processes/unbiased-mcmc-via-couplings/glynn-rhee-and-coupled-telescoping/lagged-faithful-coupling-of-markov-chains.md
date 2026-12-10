# Lagged faithful coupling of Markov chains

A lag-$1$ faithful coupling evolves two Markov chains $(X_t)_{t \ge 0}$ and $(Y_t)_{t \ge 0}$ with identical transition kernel $P$ and initial law $\pi_0$ so that $X_t$ and $Y_{t-1}$ meet at an almost surely finite time $\tau$ and remain identical for all $t \ge \tau$.

Let $P$ be a Markov transition kernel on a measurable space $(\mathcal{X}, \mathcal{B})$ and let $\pi_0$ be an initial probability distribution on $(\mathcal{X}, \mathcal{B})$. A **Markovian coupling** of $P$ is a transition kernel $\bar{P}$ on $(\mathcal{X} \times \mathcal{X}, \mathcal{B} \otimes \mathcal{B})$ whose coordinate marginals satisfy $\bar{P}((x, y), A \times \mathcal{X}) = P(x, A)$ and $\bar{P}((x, y), \mathcal{X} \times B) = P(y, B)$ for all $x, y \in \mathcal{X}$ and $A, B \in \mathcal{B}$. It is **faithful** (sticky on the diagonal) if $\bar{P}((x, x), \{(z, z) : z \in \mathcal{X}\}) = 1$ for all $x \in \mathcal{X}$.

Given a lag $L \ge 1$ (canonically $L = 1$), the **lag-$L$ coupled chain** is initialized by drawing $X_0 \sim \pi_0$, evolving $X_1, \dots, X_L$ marginally via $P$, independently drawing $Y_0 \sim \pi_0$, and then evolving $(X_t, Y_{t-L}) \sim \bar{P}((X_{t-1}, Y_{t-L-1}), \cdot)$ for all $t \ge L + 1$. Its **meeting time** is the stopping time

$$
\tau := \inf\{t \ge L : X_t = Y_{t-L}\} \in \{L, L+1, \dots\} \cup \{\infty\}.
$$

Faithfulness ensures $X_t = Y_{t-L}$ almost surely for every $t \ge \tau$, while the marginal construction ensures $X_t \stackrel{d}{=} Y_t \sim \pi_0 P^t$ for every $t \ge 0$.

## Depends on

- [Markov chain construction theorem](../../../markov-chains/construction-of-markov-chains/markov-chain-construction.md)
- [Coupling of two probability measures](../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)
- [Markovian couplings bound total-variation mixing](../../../markov-chains/mixing-time-bounds/coupling-and-total-variation-mixing/markovian-coupling-bound.md)

## Proof depends on

- [Markov chain construction theorem](../../../markov-chains/construction-of-markov-chains/markov-chain-construction.md)
- [Markov property](../../../markov-chains/markov-and-strong-markov-properties/markov-property-full.md)
- [Coupling of two probability measures](../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)
- [Markovian couplings bound total-variation mixing](../../../markov-chains/mixing-time-bounds/coupling-and-total-variation-mixing/markovian-coupling-bound.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §2.1 and §3.1, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
- N. Biswas, P. E. Jacob, and P. Vanetti, *Estimating convergence of Markov chains with L-lag couplings*, Advances in Neural Information Processing Systems 32 (2019), 7391–7401, §2, [NeurIPS Proceedings](https://proceedings.neurips.cc/paper/2019/hash/aec851e565646f6835e915293381e20a-Abstract.html).
