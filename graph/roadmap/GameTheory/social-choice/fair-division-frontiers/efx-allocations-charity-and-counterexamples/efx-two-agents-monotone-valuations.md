# EFX exists for two agents with arbitrary monotone valuations

Let $M$ be a finite set of goods with decidable equality, possibly empty. A valuation $w : 2^M \to \mathbb{R}$ is monotone if $S \subseteq T$ implies $w(S) \le w(T)$; no sign and no value at $\emptyset$ is imposed. A complete allocation of $M$ to a set $N$ of agents is a map $A : M \to N$, agent $k$ receiving the [bundle](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/bundle.md) $X_k = A^{-1}(k)$. It is [EFX](partial-efx-allocation-with-pool.md) for valuations $(v_i)_{i \in N}$ if $v_i(X_j \setminus \{g\}) \le v_i(X_i)$ for all agents $i, j$ and every good $g \in X_j$.

1. For two agents with monotone valuations $v_1, v_2$, some complete allocation is EFX.
2. For any nonempty finite set $N$ of agents with decidable equality sharing one monotone valuation $v$ ($v_i = v$ for every $i$), some complete allocation is EFX.

## Sources

- B. Plaut, T. Roughgarden, "Almost Envy-Freeness with General Valuations", SODA 2018; SIAM Journal on Discrete Mathematics 34(2) (2020), 1039–1068; numbering of arXiv:1707.04769v3: Section 4, Theorem 4.3 (statement 1) and Theorem 4.2 (statement 2), stated there for valuations $2^M \to \mathbb{R}_{\ge 0}$ with value $0$ at $\emptyset$. The extension to real-valued, unnormalized monotone valuations is derived here.
