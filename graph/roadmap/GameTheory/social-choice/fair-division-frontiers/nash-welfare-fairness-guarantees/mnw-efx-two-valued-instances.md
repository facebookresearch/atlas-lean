# Maximum Nash welfare is EFX for two-valued instances

Throughout, $N = \{1, \dots, n\}$ is a finite set of agents and $M$ a finite set of indivisible goods; agent $i$ has an additive valuation $v_i(S) = \sum_{g \in S} v_i(g)$ with $v_i(g) \ge 0$. Suppose there are real numbers $0 < a < b$ such that $v_i(g) \in \{a, b\}$ for every agent $i$ and good $g$. Then every maximum Nash welfare allocation, one that first maximizes the number of agents with positive value and, among those, maximizes the product of the positive agents' values, is envy-free up to any good: $v_i(X_i) \ge v_i(X_j \setminus \{g\})$ for all $i, j$ and all $g \in X_j$ (the positive-value case, Theorem 3.2 of the source). For binary values $v_i(g) \in \{0, 1\}$, let $B$ be a maximum Nash welfare allocation, in the same sense, of the goods that some agent values positively, and let $k$ be an agent of least value under $B$; then the allocation that gives each such good $g$ to $B(g)$, and every good valued $0$ by all agents to $k$, is envy-free up to any good (Theorem 3.1). There is a binary instance with three agents and four goods, such an allocation $B$ and an agent $k$ whose value under $B$ exceeds another agent's, for which that allocation is not envy-free up to any good.

## Remarks

The source's claims beyond the statement above. "We then obtain the complete MNW allocation $A^*$ by allocating all the zero-valued goods to one of the agents with the least value according to $B^*$." (arXiv:2001.09838v2, Section 3) "Since a 2-value instance with values $a > 1$ and $b = 0$ is equivalent to a binary instance (by normalizing the values), Theorem 3.1 above implies that we only need to focus on instances with positive values." (arXiv:2001.09838v2, Section 3.1)

## Depends on

- [Maximum Nash welfare allocation](../../../cooperative-games/fair-division-of-indivisible-goods/maximum-nash-welfare-and-pareto-optimality/is-max-nash-welfare.md)
- [Envy-freeness up to any good](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/is-efx.md)

## Proof depends on

- [Local swap inequality at a maximum Nash welfare allocation](mnw-local-swap-inequality.md)

## Sources

- G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender, A. A. Voudouris, "Maximum Nash welfare and other stories about EFX", Theoretical Computer Science 863 (2021), 69–85; IJCAI 2020. Locators follow arXiv:2001.09838v2: Section 3 (goods valued $0$ by all agents, and the four-good example), Theorem 3.1 (binary instances) and Theorem 3.2 (two positive values).
