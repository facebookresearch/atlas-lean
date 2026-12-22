# A tracial edge-loss bound for color-symmetric strategies

Let $G=(V,E)$ be a finite simple undirected graph with at least one edge, and write $u\sim v$ for adjacency. In a von Neumann algebra $M$ with faithful normal tracial state $\tau$, let $P_{1,u},P_{2,u},P_{3,u}$ be pairwise orthogonal projections summing to $1$ for each $u\in V$. Write $\|X\|_2=\tau(X^*X)^{1/2}$. Suppose the synchronous correlation $p(a,b\mid u,v)=\tau(P_{a,u}P_{b,v})$ has 3-coloring win probability at least $1-\varepsilon$ under the uniform distribution on ordered adjacent pairs, where $\varepsilon>0$. If $p(c,c\mid u,v)$ is independent of $c$ for every ordered adjacent pair $(u,v)$, then for each $c\in\{1,2,3\}$,

$$
\sum_{(u,v)\in V^2:\,u\sim v}\|P_{c,u}P_{c,v}\|_2^{1/2}\le 2|E|\varepsilon^{1/4}.
$$

## Depends on

- [Synchronous values of the 3-coloring game](synchronous-values-of-the-3-coloring-game.md)

## Proof depends on

None.

## Sources

- Samuel J. Harris, "Approximate quantum 3-colorings of graphs and the quantum Max 3-Cut problem", Communications in Mathematical Physics 407(5):91 (2026), doi:10.1007/s00220-026-05585-6; arXiv:2412.19405v1, Section 5, equation (5.1), p. 20.
