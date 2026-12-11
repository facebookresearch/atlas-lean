# A reachability loss rules out a modular mean-payoff win

Let $G$ be an integer-vector reachability game with a starting vertex and an initial vector, and let $A(G)$ be its three-module game. If player 1 cannot force the accumulated vector to be zero at a player-1 vertex in $G$, then player 1 has no modular strategy in $A(G)$ that wins the coordinatewise lower mean-payoff objective against every strategy of player 2.

## Proof sketch

Chatterjee and Velner fix a player-2 strategy that avoids the reachability target and use it afresh on the local history of every invocation of $A_2$. A play stuck in $A_1$, or one that stays in the copy of $G$, loses a clock coordinate. If the play exits $A_1$, reaches $v^*$ and loops there forever, its mean payoff in coordinate $2k+1$ is $-1$, the weight of the self-loop in that coordinate in Figure 11. If the calls keep returning, both players repeat the same local choices on each invocation. At the jump to $v^*$ the reachability vector is nonzero, so one of the first $2k$ coordinates (the vector and its negative, for a $k$-dimensional input) has negative total weight in the repeated period. Its mean payoff is negative.

## Depends on

- [Zero reachability at a player-1 vertex in an integer-vector game](integer-vector-zero-reachability.md)
- [The three-module game for integer-vector reachability](three-module-reachability-construction.md)
- [Winning modular strategies for vector mean payoff](winning-modular-vector-mean-payoff.md)

## Proof depends on

- [Two ways to lose a clock coordinate in the three-module game](clock-coordinates-force-progress.md)
- [Gale–Stewart determinacy for open winning conditions](../../../../SetTheory/determinacy/gale-stewart-games/determined-of-is-open.md) (the reachability game).

## Sources

- K. Chatterjee and Y. Velner, [“Hyperplane separation technique for multidimensional mean-payoff games”](https://doi.org/10.1016/j.jcss.2017.04.005), *Journal of Computer and System Sciences* 88 (2017), 236–259. [arXiv:1210.3141v2](https://arxiv.org/abs/1210.3141v2), §4.1, Observation 1 and Lemma 17 with its proof.
