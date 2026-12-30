# Dual program and dual strategies of the Tsaknakis–Spirakis algorithm

Let $(R, C)$ be an $n \times n$ bimatrix game with entries $R_{kl}$ and $C_{kl}$, with the notation of [regrets and maximum regret of a mixed profile](regrets-and-maximum-regret-of-a-bimatrix-profile.md), and let $\delta > 0$.

- **Dual program.** At a profile $(x, y)$, the dual of the primal program of the [descent phase](tsaknakis-spirakis-descent-phase.md), in the source's form, maximizes $P\,R(x, y) + Q\,C(x, y) + a + b$ over real numbers $p_i \ge 0$ for $i \in B_r(y)$, $q_j \ge 0$ for $j \in B_c(x)$, $a$ and $b$, where $P = \sum_{i \in B_r(y)} p_i$ and $Q = \sum_{j \in B_c(x)} q_j$, subject to $P + Q = 1$ and, for all $1 \le k, l \le n$,

    $$a \le -\sum_{i \in B_r(y)} R(e_k, y)\, p_i + \sum_{j \in B_c(x)} \bigl(C_{kj} - C(e_k, y)\bigr)\, q_j, \qquad b \le -\sum_{j \in B_c(x)} C(x, e_l)\, q_j + \sum_{i \in B_r(y)} \bigl(R_{il} - R(x, e_l)\bigr)\, p_i.$$

- **Dual strategies and parameters.** Let $(x_s, y_s)$ be an output of the descent phase for $\delta$, and fix an optimal solution of the dual program at $(x_s, y_s)$, with its numbers $P$ and $Q = 1 - P$. When $P > 0$, the dual strategy $w \in \Delta_n$ of the row player has $w_i = p_i / P$ for $i \in B_r(y_s)$ and $w_i = 0$ otherwise; when $Q > 0$, the dual strategy $z \in \Delta_n$ of the column player has $z_j = q_j / Q$ for $j \in B_c(x_s)$ and $z_j = 0$ otherwise. When $0 < P < 1$, so that both are defined, the parameters are

    $$\lambda = R(w, z) - R(x_s, z), \qquad \mu = C(w, z) - C(w, y_s).$$

The source writes these formulas without treating the cases $P = 0$ and $P = 1$.

## Depends on

- [Regrets and maximum regret of a mixed profile in a bimatrix game](regrets-and-maximum-regret-of-a-bimatrix-profile.md)
- [Descent phase of the Tsaknakis–Spirakis algorithm](tsaknakis-spirakis-descent-phase.md)

## Proof depends on

None (definition).

## Sources

- A. Deligkas, M. Fasoulakis and E. Markakis, *A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games*, ACM Transactions on Algorithms 19(4) (2023), article 31 (not read; unverified); read in arXiv:2204.11525v2, <https://arxiv.org/abs/2204.11525v2>: §3, the dual program and the dual strategies, p. 5, and the parameters, equation (1), p. 6.
- H. Tsaknakis and P. G. Spirakis, *An optimization approach for approximate Nash equilibria*, Internet Mathematics 5(4) (2008), 365–382, whose algorithm the source presents in §3 (not read; unverified). <https://doi.org/10.1080/15427951.2008.10129172>
