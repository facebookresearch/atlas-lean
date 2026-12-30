# Regrets and maximum regret of a mixed profile in a bimatrix game

Let $n \ge 1$ and let $R$ and $C$ be real $n \times n$ matrices, the payoff matrices of the row player and of the column player. Write $\Delta_n$ for the set of probability vectors in $\mathbb{R}^n$, $e_i$ for the $i$-th unit vector, and, for a mixed profile $(x, y) \in \Delta_n \times \Delta_n$, $R(x, y) = x^\top R y$ and $C(x, y) = x^\top C y$ for the [expected payoffs](../../bimatrix-games-and-the-lemke-howson-algorithm/bilin-payoff.md) of the two players.

- The sets of pure best responses of the row player to $y$ and of the column player to $x$ (see the pure best responses [of player 1](../../bimatrix-games-and-the-lemke-howson-algorithm/best-responses.md) and [of player 2](../../bimatrix-games-and-the-lemke-howson-algorithm/best-responses-2.md)) are

    $$B_r(y) = \Bigl\{ i : R(e_i, y) = \max_{1 \le k \le n} R(e_k, y) \Bigr\}, \qquad B_c(x) = \Bigl\{ j : C(x, e_j) = \max_{1 \le l \le n} C(x, e_l) \Bigr\}.$$

- The row player's regret and the column player's regret at $(x, y)$ are

    $$\mathrm{reg}_r(x, y) = \max_{1 \le i \le n} R(e_i, y) - R(x, y), \qquad \mathrm{reg}_c(x, y) = \max_{1 \le j \le n} C(x, e_j) - C(x, y).$$

- The maximum regret at $(x, y)$ is $g(x, y) = \max\{\mathrm{reg}_r(x, y), \mathrm{reg}_c(x, y)\}$.

## Depends on

- [Expected payoffs in a bimatrix game](../../bimatrix-games-and-the-lemke-howson-algorithm/bilin-payoff.md)
- [Pure best responses of player 1](../../bimatrix-games-and-the-lemke-howson-algorithm/best-responses.md)
- [Pure best responses of player 2](../../bimatrix-games-and-the-lemke-howson-algorithm/best-responses-2.md)

## Proof depends on

None (definition).

## Sources

- A. Deligkas, M. Fasoulakis and E. Markakis, *A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games*, ACM Transactions on Algorithms 19(4) (2023), article 31 (not read; unverified); read in arXiv:2204.11525v2, <https://arxiv.org/abs/2204.11525v2>: §2, pp. 3–4, for the payoffs, the best responses and the regrets; §3, p. 4, for the maximum regret.
