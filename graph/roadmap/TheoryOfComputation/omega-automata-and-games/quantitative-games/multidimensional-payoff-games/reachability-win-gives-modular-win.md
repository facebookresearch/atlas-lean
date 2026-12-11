# A reachability win gives a modular mean-payoff win

Let $G$ be an integer-vector reachability game with initial vector $\nu$ and starting vertex $v_0$, and let $A(G)$ be its three-module game. If player 1 can force a prefix ending at a player-1 vertex with accumulated vector zero (including $\nu$) from $v_0$, then player 1 has a modular strategy in $A(G)$ that ensures nonnegative lower mean payoff in every coordinate against every strategy of player 2.

## Proof sketch

Fix a winning reachability strategy. By König's lemma there is one bound $n$ on the number of moves it takes to reach the target, over all opponent plays. In $A_1$ player 1 loops $n$ times and exits. In $A_2$ player 1 follows the reachability strategy until the target is reached, takes the edge to $v^*$, and, if the local play used $m$ moves of $G$, loops $n-m$ times there before exiting. Both choices use only the current invocation. Chatterjee and Velner show that every resulting play has mean payoff zero in every coordinate.

## Depends on

- [Zero reachability at a player-1 vertex in an integer-vector game](integer-vector-zero-reachability.md)
- [The three-module game for integer-vector reachability](three-module-reachability-construction.md)
- [Winning modular strategies for vector mean payoff](winning-modular-vector-mean-payoff.md)

## Proof depends on

- [König's lemma for finitely branching graphs](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Sources

- K. Chatterjee and Y. Velner, [“Hyperplane separation technique for multidimensional mean-payoff games”](https://doi.org/10.1016/j.jcss.2017.04.005), *Journal of Computer and System Sciences* 88 (2017), 236–259. [arXiv:1210.3141v2](https://arxiv.org/abs/1210.3141v2), §4.1, Lemma 18 and its proof.
