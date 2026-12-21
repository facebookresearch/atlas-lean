# Spectral-gap improvement of derandomized squaring

Let $V, K, L$ be finite sets of sizes $N, D, d$, respectively, with $D, d \ge 1$ and equality decidable on $V$ and $K$. The vertex set $V$ may be empty. Let $G$ and $H$ be regular multigraphs given by rotation maps on $V \times K$ and $K \times L$, respectively. Suppose $G$ is an [$(N, D, \lambda)$-graph](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/zig-zag-product-and-explicit-expanders/is-ndlambda-graph.md) and $H$ is a $(D, d, \mu)$-graph, with $\lambda, \mu \in [0, 1]$.

The [derandomized square](rozenman-vadhan-derandomized-squaring.md) $G \circledS H$ has vertex set $V$ and edge labels $K \times L$. Write $W$ for its normalized walk matrix and $\gamma$ for the least $c \ge 0$ such that $\lVert W x\rVert_2 \le c\lVert x\rVert_2$ for every real vector $x$ orthogonal to constants. Then $G \circledS H$ is an $(N, D d, \gamma)$-graph and

$$
\gamma \le 1 - (1 - \lambda^2)(1 - \mu) = \lambda^2 + \mu - \lambda^2 \mu \le \lambda^2 + \mu.
$$

The first upper bound $1 - (1 - \lambda^2)(1 - \mu)$ is at most $1$.

## Proof

Let $A_G$ and $A_H$ be the normalized random-walk matrices of $G$ and $H$, and write $J_D$ for the $D \times D$ all-$(1/D)$ matrix. Decompose $A_H = (1 - \mu) J_D + \mu E$ where $E$ is a symmetric operator of spectral norm at most $1$ on $\mathbb{R}^D$ (since $A_H$ preserves the constant vector and has spectral norm at most $\mu$ on its orthogonal complement). Lifting to the edge space $\mathbb{R}^N \otimes \mathbb{R}^D$, the normalized walk matrix of $G \circledS H$ decomposes as a convex combination $(1 - \mu) A_G^2 + \mu B$, where $B$ has spectral norm at most $1$ on vectors orthogonal to constants on $\mathbb{R}^N$. Since $A_G^2$ has norm at most $\lambda^2$ on that subspace, the triangle inequality yields norm at most $(1 - \mu)\lambda^2 + \mu = 1 - (1 - \lambda^2)(1 - \mu)$.

## Sources

- E. Rozenman and S. Vadhan, [*Derandomized Squaring of Graphs*](https://doi.org/10.1007/11538462_37), *Proceedings of APPROX–RANDOM 2005*, LNCS 3624, pp. 436–447, 2005, Theorem 3.2 (not read; unverified).
