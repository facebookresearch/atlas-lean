# Maximum Nash welfare is EFX for two-valued instances

Let $N$ be a finite set of agents and $M$ a finite set of indivisible goods, and let agent $i$ have an additive valuation $v_i(S) = \sum_{g \in S} v_i(g)$. Suppose there are real numbers $0 < a < b$ such that $v_i(g) \in \{a, b\}$ for every agent $i$ and good $g$. Then every [maximum Nash welfare allocation](../../../cooperative-games/fair-division-of-indivisible-goods/maximum-nash-welfare-and-pareto-optimality/is-max-nash-welfare.md) $X$, one that first maximizes the number of agents with positive value and, among those, maximizes the product of their values, is [envy-free up to any good](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/is-efx.md): $v_i(X_j \setminus \{g\}) \le v_i(X_i)$ for all agents $i, j$ and every good $g \in X_j$.

## Sources

- G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender, A. A. Voudouris, "Maximum Nash welfare and other stories about EFX", Theoretical Computer Science 863 (2021), 69–85; IJCAI 2020; arXiv:2001.09838v2, <https://doi.org/10.48550/arXiv.2001.09838>, Theorem 3.2, p. 8 (numbering of arXiv:2001.09838v2).
