# Stability of Optimistic Hedge iterates

Let there be $n$ actions $a \in \{1, \dots, n\}$, and let $\eta \ge 0$ be the step size. Let $\ell_0, \ell_1, \ell_2, \dots \in [0, 1]^n$ be loss vectors: $\ell_t$ is the loss vector of round $t \ge 1$ and $\ell_0$ is the initial prediction. Let $x_1, x_2, \dots \in \mathbb{R}^n$, where $x_1$ has positive coordinates summing to $1$ and, for every $t \ge 1$, [Optimistic Hedge](optimistic-hedge-in-games.md) sets $x_{t+1}$ to the [exponential reweighting](../../no-regret-dynamics/exp-weight.md) of $x_t$ by the exponents $-\eta\,(2\ell_t(a) - \ell_{t-1}(a))$:

$$
x_{t+1}(a) = \frac{x_t(a) \exp\bigl(-\eta\,(2\ell_t(a) - \ell_{t-1}(a))\bigr)}{\sum_{b} x_t(b) \exp\bigl(-\eta\,(2\ell_t(b) - \ell_{t-1}(b))\bigr)}.
$$

Then for every $t \ge 1$ and every action $a$, $x_t(a) > 0$, and consecutive iterates satisfy

$$
\exp(-3\eta) \le \frac{x_{t+1}(a)}{x_t(a)} \le \exp(3\eta), \qquad \frac{x_{t+1}(a)}{x_t(a)} \le \exp(6\eta), \qquad \frac{x_t(a)}{x_{t+1}(a)} \le \exp(6\eta).
$$

## Related topics

The page [Optimistic Hedge in a repeated normal-form game](optimistic-hedge-in-games.md) defines this update for each player $i$ of a finite game, with step size $\eta > 0$, started from the uniform strategy with $\ell_i^0 = 0$.

## Sources

- C. Daskalakis, M. Fishelson, N. Golowich, "Near-Optimal No-Regret Learning in General Games", NeurIPS 2021, arXiv:2108.06924 (numbering of v2), §2, update (1), and Appendix C.3, proof of Lemma 4.2. The bound $\exp(3\eta)$, and the extension to any loss sequence in $[0, 1]^n$, any positive first strategy, any initial prediction in $[0, 1]^n$ and $\eta = 0$, are derived here. The source states the bound $\exp(6\eta)$ for this update in a game, started from the uniform strategy with $\ell^0 = 0$.
