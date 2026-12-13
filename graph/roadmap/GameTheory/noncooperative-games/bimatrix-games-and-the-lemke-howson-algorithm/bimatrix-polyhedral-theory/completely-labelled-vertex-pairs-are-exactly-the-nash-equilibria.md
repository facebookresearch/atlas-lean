# Completely labelled vertex pairs are exactly the Nash equilibria

Let $(A, B)$ be a bimatrix game with finite sets $M$ and $N$ of pure strategies and all payoffs positive, with [best response regions](best-response-polytopes-of-a-bimatrix-game.md) $P = \{x \in \mathbb{R}^M : x \ge 0,\ B^\top x \le \mathbf 1\}$ and $Q = \{y \in \mathbb{R}^N : A y \le \mathbf 1,\ y \ge 0\}$. A point $x \in P$ has the label $i \in M$ if $x_i = 0$ and the label $j \in N$ if $(B^\top x)_j = 1$; a point $y \in Q$ has the label $i \in M$ if $(Ay)_i = 1$ and the label $j \in N$ if $y_j = 0$; a pair $(x, y) \in P \times Q$ is *completely labelled* if every element of $M \sqcup N$ is a label of $x$ or of $y$.

1. If $(x, y) \in P \times Q$ is completely labelled and $(x, y) \ne (0, 0)$, then $\bigl(x / \sum_i x_i,\ y / \sum_j y_j\bigr)$ is a Nash equilibrium.
2. Conversely, if $(\bar x, \bar y)$ is a Nash equilibrium, with payoffs $u = \bar x^\top A \bar y$ to the row player and $v = \bar x^\top B \bar y$ to the column player, then $(\bar x / v, \bar y / u)$ is completely labelled and different from $(0, 0)$, and the normalisation of part 1 takes it back to $(\bar x, \bar y)$.
3. If the game is [nondegenerate](../is-nondegenerate.md), then for every completely labelled pair $(x, y)$, $x$ is a vertex of $P$ and $y$ is a vertex of $Q$.

## Sources

- Bernhard von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive Form", Algorithmic Game Theory, Cambridge University Press, 2007, Section 3.3: the polytopes (3.6) and their labels, Proposition 3.1 and Definition 3.2. The source gives the label counts of nondegenerate games; that every completely labelled pair of a nondegenerate game is a pair of vertices is derived here from them.
