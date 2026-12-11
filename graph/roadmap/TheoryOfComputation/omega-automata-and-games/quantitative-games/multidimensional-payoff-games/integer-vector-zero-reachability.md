# Zero reachability at a player-1 vertex in an integer-vector game

Fix a finite directed graph with a starting vertex $v_0$, at least one outgoing edge per vertex, and a partition of its vertices between players 1 and 2. Each edge $e$ has a weight $w(e)\in\mathbb Z^k$, and the initial vector is $\nu\in\mathbb Z^k$. The owner of the current vertex chooses the next edge. Taking it adds its weight to the vector; moves are not restricted by the signs of the coordinates.

An infinite play $v_0e_0v_1e_1\cdots$ is winning for player 1 if some finite prefix ends at a player-1 vertex with vector zero: for some $t\ge 0$,

$$
v_t\in V_1 \quad\text{and}\quad \nu+\sum_{j=0}^{t-1}w(e_j)=\mathbf 0,
$$

where $V_1$ is the set of vertices owned by player 1. Player 1 wins from $v_0$ if one strategy enforces this condition against every strategy of player 2. The witnessing prefix may depend on the play.

## Depends on

- [Arenas, strategies and memory structures](../../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)

## Proof depends on

None.

## Sources

- K. Chatterjee and Y. Velner, [“Hyperplane separation technique for multidimensional mean-payoff games”](https://doi.org/10.1016/j.jcss.2017.04.005), *Journal of Computer and System Sciences* 88 (2017), 236–259. [arXiv:1210.3141v2](https://arxiv.org/abs/1210.3141v2), §2, “Game graphs” and “Strategies”; §4.1, “Reachability games over $\mathbb Z^k$”, immediately before Lemma 16.
