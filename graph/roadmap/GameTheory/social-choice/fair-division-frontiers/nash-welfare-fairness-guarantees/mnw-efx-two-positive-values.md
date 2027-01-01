# Maximum Nash welfare is EFX for two positive values

Let $N$ be a finite set of agents and $M$ a finite set of indivisible goods, both with decidable equality. Agent $i$ has an additive valuation $v_i(S) = \sum_{g \in S} v_i(g)$ on bundles $S \subseteq M$. Suppose there are real numbers $0 < a < b$ such that $v_i(g) \in \{a,b\}$ for every agent $i$ and good $g$.

An allocation $X : M \to N$ gives agent $i$ the bundle $X_i = \{g \in M : X(g) = i\}$. A maximum Nash welfare allocation first maximizes the number of agents with $v_i(X_i) > 0$ and, subject to that, maximizes the product of those agents' values (the empty product is $1$).

Then every maximum Nash welfare allocation $X$ is envy-free up to any good (the positive-value case, Theorem 3.2 of the source) (not read; unverified). That is, $X$ satisfies EFX:

$$
v_i(X_i) \ge v_i(X_j \setminus \{g\}) \qquad (i,j \in N,\ g \in X_j).
$$

The condition is vacuous for an empty bundle $X_j$. With no agents, the only possible allocation is the empty one on an empty set of goods.

## Sources

- G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender, A. A. Voudouris, "Maximum Nash welfare and other stories about EFX", Theoretical Computer Science 863 (2021), 69–85; IJCAI 2020; arXiv:2001.09838v2, <https://doi.org/10.48550/arXiv.2001.09838> (not read; unverified).
