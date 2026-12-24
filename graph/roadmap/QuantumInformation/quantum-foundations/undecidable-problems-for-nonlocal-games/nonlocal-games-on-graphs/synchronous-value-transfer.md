# A lower bound on synchronous game value from the 3-coloring value

**Value bound (Harris, Theorem 5.13, for $q$ and $qa$).** There is a polynomial $h$ in two variables with the following property. Let $\mathcal G=(I,O,\lambda)$ be a synchronous game with question set $I=\{1,\ldots,n\}$ and answer set $O=\{1,\ldots,m\}$, where $n\ge2$ and $m\ge3$. The rule $\lambda:O^2\times I^2\to\{0,1\}$ rejects different answers to the same question. Let $G_\lambda$ be the [associated graph](synchronous-game-coloring-graph.md).

Write $\pi_u$ for the uniform distribution on $I^2$ and $\pi_{\mathrm{edges}}$ for the uniform distribution on ordered adjacent vertex pairs of $G_\lambda$. For the quantum model $t=q$ or the quantum-approximate model $t=qa$, let $\omega_t^s$ denote the [supremum of winning probabilities over synchronous correlations](synchronous-values-of-the-3-coloring-game.md) in that model. For every $\delta>0$,

$$
\omega_t^s(\operatorname{Hom}(G_\lambda,K_3),\pi_{\mathrm{edges}})\ge 1-\delta
\quad\Longrightarrow\quad
\omega_t^s(\mathcal G,\pi_u)\ge 1-h(n,2^m)\sqrt{\delta}.
$$

Here $\operatorname{Hom}(G_\lambda,K_3)$ is the 3-coloring game. The bound does not require the quantum supremum to be attained.

## Depends on

- [The 3-coloring graph associated with a synchronous game](synchronous-game-coloring-graph.md)
- [Synchronous values of the 3-coloring game](synchronous-values-of-the-3-coloring-game.md)

## Proof depends on

- [A tracial bound for compressed losing-answer products](compressed-losing-answer-bound.md)
- [A tracial edge-loss bound for color-symmetric strategies](color-symmetric-edge-loss-bound.md)

## Expansion

- The projection rounding result of Lemma 2.7.
- The strategy reconstruction estimate of Theorem 5.11.

## Sources

- Samuel J. Harris, "Approximate quantum 3-colorings of graphs and the quantum Max 3-Cut problem", *Communications in Mathematical Physics* 407(5):91, 2026, doi:[10.1007/s00220-026-05585-6](https://doi.org/10.1007/s00220-026-05585-6). Numbering of the version read, arXiv:2412.19405v1: Theorem 6.3, Theorem 5.13 and Section 6.
