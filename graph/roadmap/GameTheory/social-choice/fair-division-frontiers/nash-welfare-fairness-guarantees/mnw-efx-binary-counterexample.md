# Giving all-zero goods to an agent of higher value can violate EFX

There is a binary instance with a set $N$ of three agents and a set $M$ of four indivisible goods for which the following holds (the example in §3, p. 7 of arXiv:2001.09838v2) (not read; unverified). The agents have additive valuations $v_i(S) = \sum_{g \in S} v_i(g)$ on bundles $S \subseteq M$, with $v_i(g) \in \{0,1\}$ for every agent $i$ and good $g$. Write $P = \{g \in M : \exists i \in N,\ v_i(g) > 0\}$.

There is a maximum Nash welfare allocation $B : P \to N$ and an agent $k$ whose value under $B$ exceeds another agent's: $v_k(B_k) > v_i(B_i)$ for some $i \in N$, where $B_i = \{g \in P : B(g) = i\}$. Here $B$ first maximizes the number of agents with $v_i(B_i) > 0$ and then the product of those agents' values (the empty product is $1$).

The allocation $X : M \to N$ that keeps $X(g) = B(g)$ for $g \in P$ and gives every good in $M \setminus P$ to $k$ is not envy-free up to any good (EFX). That is, writing $X_j = \{g \in M : X(g) = j\}$, there exist agents $r,s$ and a good $g \in X_s$ such that

$$
v_r(X_r) < v_r(X_s \setminus \{g\}).
$$

## Sources

- G. Amanatidis, G. Birmpas, A. Filos-Ratsikas, A. Hollender, A. A. Voudouris, "Maximum Nash welfare and other stories about EFX", Theoretical Computer Science 863 (2021), 69–85; IJCAI 2020; arXiv:2001.09838v2, <https://doi.org/10.48550/arXiv.2001.09838> (not read; unverified).
