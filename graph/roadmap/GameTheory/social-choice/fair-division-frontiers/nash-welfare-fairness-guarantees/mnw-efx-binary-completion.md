# Completing a binary maximum Nash welfare allocation to obtain EFX

Let $N$ be a finite set of agents and $M$ a finite set of indivisible goods, both with decidable equality. Each agent $i$ has an additive valuation $v_i(S) = \sum_{g \in S} v_i(g)$ on bundles $S \subseteq M$, with $v_i(g) \in \{0,1\}$ for every good $g$. Let $P = \{g \in M : \exists i \in N,\ v_i(g) > 0\}$.

Let $B : P \to N$ be a maximum Nash welfare allocation of $P$. Writing $B_i = \{g \in P : B(g) = i\}$, this means that $B$ first maximizes the number of agents with $v_i(B_i) > 0$ and then the product of those agents' values (the empty product is $1$). Let $k \in N$ be any agent of least value under $B$, so $v_k(B_k) \le v_i(B_i)$ for every $i \in N$. This choice requires an agent even when $P$ is empty.

Let $X : M \to N$ give each good $g \in P$ to $B(g)$ and every good valued $0$ by all agents to $k$. Then $X$ is envy-free up to any good (EFX), including goods valued at zero by all agents (Theorem 3.1 with the convention in §3, p. 7 of arXiv:2001.09838v2) (not read; unverified). With $X_i = \{g \in M : X(g) = i\}$, this means

$$
v_i(X_i) \ge v_i(X_j \setminus \{g\}) \qquad (i,j \in N,\ g \in X_j).
$$

The condition is vacuous for an empty bundle $X_j$.

## Sources

- G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender, A. A. Voudouris, "Maximum Nash welfare and other stories about EFX", Theoretical Computer Science 863 (2021), 69–85; IJCAI 2020; arXiv:2001.09838v2, <https://doi.org/10.48550/arXiv.2001.09838> (not read; unverified).
