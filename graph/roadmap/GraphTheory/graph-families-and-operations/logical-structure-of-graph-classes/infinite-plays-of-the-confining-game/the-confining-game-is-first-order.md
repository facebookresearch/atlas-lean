# The confining game is described by first-order formulas

Fix $r\in\mathbb N$, and play the [confining game with quantifier-free definable separation](../flipper-game-stability/confining-game-with-definable-separation.md) at radius $r$. A *position after round $i$* ($i\ge0$) is a tuple $p=(c_1,s_1,\dots,c_i,s_i)$ of vertices; it is *legal* if, for $1\le j\le i$, the arena $A_{j-1}$ has at least two vertices and $c_j\in A_{j-1}$, where the arenas $A_j$ are computed from the moves. Moves are made only while the arena has at least two vertices; at a singleton arena the game is already won.

1. For every $i\ge0$ there is a formula $\alpha_i(w;c_1,\dots,c_i,s_1,\dots,s_{i-1})$ in the first-order language of graphs such that in every simple undirected graph $G$ and for all vertices $c_1,\dots,c_i,s_1,\dots,s_{i-1}$ of $G$, legal or not, the set of the $w$ with $G\models\alpha_i(w;\bar c,\bar s)$ is the set $A_i$ given by the recursion $A_0=V(G)$ and

    $$
    A_l=\{w\in A_{l-1}:w\text{ is not }r\text{-separated from }c_l\text{ over }\{s_1,\dots,s_{l-1}\}\}\qquad(1\le l\le i).
    $$

    If $G$ is nonempty and the position is legal, then $A_i$ is the arena of the game after round $i$; in this case it is nonempty, and $c_i\in A_i$ if $i\ge1$. For moves that are not legal the set $A_i$ can be empty.
2. For all $i\ge0$ and $m\ge1$ there is a formula $W_m(p)$ in the variables of a position after round $i$ such that for every nonempty simple undirected graph $G$ and every legal position $p$ after round $i$, Flipper has a strategy from $p$ that forces a win at one of the rounds $i+1,\dots,i+m$ if and only if $G\models W_m(p)$. Moreover $W_m(p)$ implies $W_{m+1}(p)$ in every graph and for every tuple $p$, legal or not; only for legal positions does $W_m(p)$ describe the game.

In particular, for each $k\ge1$ the sentence $\varphi_k=W_k(\,)$ for the empty position holds in a nonempty graph exactly when Flipper wins the game on it within $k$ rounds, and $\varphi_k$ implies $\varphi_{k+1}$.

## Depends on

- [The confining game with quantifier-free definable separation](../flipper-game-stability/confining-game-with-definable-separation.md)
- [Separation by flips over marked vertices](../flipper-game-stability/separation-over-marked-vertices.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
