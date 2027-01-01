# Robot games as reachability games over the integer plane

Let $A,E\subseteq\mathbb Z^2$ be nonempty finite sets and $x_0\in\mathbb Z^2$, a [two-dimensional robot game](../../infinite-state-games/robot-games/two-dimensional-robot-games-are-undecidable.md) in which Adam adds vectors of $A$ and Eve vectors of $E$. Put $u=(1,0)$ and build the following [reachability game over $\mathbb Z^2$](reachability-games-over-integer-vectors.md).

- Vertices: $\alpha$ and $p_a$ for $a\in A$, of player 2; $\gamma$ and $q_e$ for $e\in E$, of player 1.
- Edges: $\alpha\to p_a$ of weight $2a+u$ and $p_a\to\gamma$ of weight $0$, for $a\in A$; $\gamma\to q_e$ of weight $2e-u$ and $q_e\to\alpha$ of weight $0$, for $e\in E$.
- Initial vector $2x_0$ and initial vertex $\alpha$.

Then player 1 wins this game from $\alpha$ if and only if Eve has a winning strategy in the robot game $(A,E)$ from $x_0$. The game is computed from $(A,E,x_0)$.

Every vertex has an outgoing edge, and between two vertices there is at most one edge.

## Depends on

- [Reachability games over integer vectors](reachability-games-over-integer-vectors.md)
- [Arenas, strategies and memory structures](../../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md), for strategies
- [Two-dimensional robot games are undecidable](../../infinite-state-games/robot-games/two-dimensional-robot-games-are-undecidable.md), for robot games

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- R. Niskanen, I. Potapov and J. Reichert, "Undecidability of Two-dimensional Robot Games", in *41st International Symposium on Mathematical Foundations of Computer Science (MFCS 2016)*, Leibniz International Proceedings in Informatics 58, 2016, article 73, doi:[10.4230/LIPIcs.MFCS.2016.73](https://doi.org/10.4230/LIPIcs.MFCS.2016.73), Section 2, for robot games.
- The construction and its proof are derived here.
