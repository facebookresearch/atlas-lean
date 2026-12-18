# A fixed-dimensional entanglement-assisted sum-rate gap

Let $A\in\mathbb{F}_2^{m\times n}$ and $b\in\mathbb{F}_2^m$, where $m,n\ge 1$ are integers and $\mathbb{F}_2=\{0,1\}$ has arithmetic modulo $2$. Write $[r]=\{1,\ldots,r\}$ for each integer $r\ge 1$ and $V_i=\{k\in[n]:A_{ik}\ne 0\}$. The [nonlocal game](../../quantum-foundations/two-player-nonlocal-games-classical-and-entangled-values.md) $G_{A,b}$ has question sets $[m]$ and $[n]$ and answer sets $\mathbb{F}_2^n$ and $\mathbb{F}_2$. Every question pair $(i,j)$ is asked, and answers $(y,z)$ win precisely when

$$
\sum_{k\in V_i}y_k=b_i\quad\text{and}\quad(j\notin V_i\ \text{or}\ z=y_j).
$$

Assume $mn\ge 2$, and let $N_{G_{A,b}}$ be the [multiple access channel](multiple-access-channel-of-a-nonlocal-game.md) of $G_{A,b}$. If $G_{A,b}$ has no perfect [finite-dimensional entangled strategy](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md), where perfect means winning every question pair with probability $1$, then for every integer $d\ge 1$ there is $\eta_{A,b,d}>0$ such that every $(R_1,R_2)$ in the [$d$-entanglement-assisted achievable rate region](entanglement-assisted-rate-region-of-a-multiple-access-channel.md) $\mathcal{C}^{(1)}_{\mathrm{EA},d}(N_{G_{A,b}})$ satisfies

$$
R_1+R_2\le\log m+\log n-\eta_{A,b,d}.
$$

## Depends on

- [Two-player nonlocal games: classical and entangled values](../../quantum-foundations/two-player-nonlocal-games-classical-and-entangled-values.md)
- [Entangled strategies and the entangled value of a game](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/entangled-nonlocal-games/entangled-strategies-and-entangled-value.md)
- [Multiple access channel of a nonlocal game](multiple-access-channel-of-a-nonlocal-game.md)
- [Entanglement-assisted rate region of a multiple access channel](entanglement-assisted-rate-region-of-a-multiple-access-channel.md)

## Expansion

- Prove that for every two-player nonlocal game $G$ with finite question sets $\mathcal X_1,\mathcal X_2$ and finite answer sets, every class $U$ of strategies whose winning probabilities on $G$ have supremum $\omega_U(G)<1$, and every $\delta$ with $0<\delta<-\log\omega_U(G)$, there is $\varepsilon>0$ such that, for every product distribution of the questions and every strategy in $U$, the questions $X_1,X_2$, answers $Y_1,Y_2$ and output $Z$ of the multiple access channel $N_G$ of $G$ satisfy $I(X_1Y_1X_2Y_2;Z)\le\max\{(1-\varepsilon)(\log|\mathcal X_1|+\log|\mathcal X_2|),\ \log|\mathcal X_1|+\log|\mathcal X_2|-\delta\}$ (Leditzky, Alhejji, Levin and Smith, Proposition 3).

## Sources

- F. Leditzky, M. A. Alhejji, J. Levin and G. Smith, "Playing games with multiple access channels", *Nature Communications* 11 (2020), 1497, arXiv:1909.02479v2, Appendix D, proof of Proposition 8.
