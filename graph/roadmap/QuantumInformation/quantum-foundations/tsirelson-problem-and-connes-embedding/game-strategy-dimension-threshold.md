# Minimum synchronous strategy dimension at a winning threshold

Let $G$ be a two-player one-round nonlocal game with finite nonempty shared question and answer sets $X$ and $A$, question distribution $\mu$ on $X\times X$, and acceptance predicate $D:X\times X\times A\times A\to\{0,1\}$. For a real threshold $p\in[0,1]$, define $E(G,p)$ as the least positive integer $d$ such that a tracial synchronous strategy on $H=\mathbb C^d$ wins $G$ with probability at least $p$. Set $E(G,p)=\infty$ if no such $d$ exists. For a strategy with trace $\tau$ and measurements $(P_x^a)_{a\in A}$ indexed by $x\in X$, the winning probability is

$$
\sum_{x,y\in X}\sum_{a,b\in A}\mu(x,y)\,D(x,y,a,b)\,\tau(P_x^aP_y^b).
$$

The dimension $d$ is measured in the tracial description of the strategy.

## Depends on

- [Two-player nonlocal games: classical and entangled values](../two-player-nonlocal-games-classical-and-entangled-values.md)
- [Tracial synchronous strategy for a nonlocal game](tracial-synchronous-game-strategy.md)

## Proof depends on

None.

## Sources

- H. Mousavi, S. S. Nezhadi and H. Yuen, "Nonlocal games, compression theorems, and the arithmetical hierarchy", STOC 2022, doi:10.1145/3519935.3519949, arXiv:2110.04651v2, Section 2.4, p. 26.
