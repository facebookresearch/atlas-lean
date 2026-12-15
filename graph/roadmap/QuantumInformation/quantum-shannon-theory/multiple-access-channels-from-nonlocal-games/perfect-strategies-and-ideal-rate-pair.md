# Perfect strategies and the ideal rate pair

Let $A\in\mathbb{F}_2^{m\times n}$ and $b\in\mathbb{F}_2^m$, where $m,n\ge 1$ are integers and $\mathbb{F}_2=\{0,1\}$ has arithmetic modulo $2$. Write $[r]=\{1,\ldots,r\}$ for each integer $r\ge 1$ and $V_i=\{k\in[n]:A_{ik}\ne 0\}$. The [nonlocal game](../../quantum-foundations/two-player-nonlocal-games-classical-and-entangled-values.md) $G_{A,b}$ has question sets $[m]$ and $[n]$ and answer sets $\mathbb{F}_2^n$ and $\mathbb{F}_2$. Every question pair $(i,j)$ is asked, and answers $(y,z)$ win precisely when

$$
\sum_{k\in V_i}y_k=b_i\quad\text{and}\quad(j\notin V_i\ \text{or}\ z=y_j).
$$

Let $N_{G_{A,b}}$ be the [multiple access channel](multiple-access-channel-of-a-nonlocal-game.md) of $G_{A,b}$, and let $\mathcal{C}^{(1)}_{\mathrm{EA}}(N_{G_{A,b}})$ be its [entanglement-assisted achievable rate region](entanglement-assisted-rate-region-of-a-multiple-access-channel.md), the union over all finite local dimensions. A [finite-dimensional entangled strategy](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md) is perfect if it wins every question pair with probability $1$. If $mn\ge 2$, then

$$
(\log m,\log n)\in\mathcal{C}^{(1)}_{\mathrm{EA}}(N_{G_{A,b}})
\quad\Longleftrightarrow\quad
G_{A,b}\text{ has a perfect finite-dimensional entangled strategy}.
$$

## Depends on

- [Two-player nonlocal games: classical and entangled values](../../quantum-foundations/two-player-nonlocal-games-classical-and-entangled-values.md)
- [Entangled strategies and the entangled value of a game](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [Multiple access channel of a nonlocal game](multiple-access-channel-of-a-nonlocal-game.md)
- [Entanglement-assisted rate region of a multiple access channel](entanglement-assisted-rate-region-of-a-multiple-access-channel.md)

## Proof depends on

- [Entangled strategies and the entangled value of a game](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [A fixed-dimensional entanglement-assisted sum-rate gap](fixed-dimensional-entanglement-assisted-sum-rate-gap.md)
- [Multiple access channel of a nonlocal game](multiple-access-channel-of-a-nonlocal-game.md)
- [Entanglement-assisted rate region of a multiple access channel](entanglement-assisted-rate-region-of-a-multiple-access-channel.md)

## Sources

- F. Leditzky, M. A. Alhejji, J. Levin and G. Smith, "Playing games with multiple access channels", *Nature Communications* 11 (2020), 1497, arXiv:1909.02479v2, Appendix D, proof of Proposition 8.
