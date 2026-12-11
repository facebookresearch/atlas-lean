# The three-module game for integer-vector reachability

Let $G$ be a reachability game on $\mathbb Z^k$ with edge weights $w$, starting vertex $v_0$ and initial vector $\nu$. Chatterjee and Velner associate to it a hierarchical game $A(G)$ with three modules and $2k+2$ weight coordinates. Write a weight as two blocks of $k$ coordinates followed by two single coordinates; $\mathbf 0_k$ is a zero block.

- The initial module $A_0$ has no exit. It calls $A_1$, then $A_2$, and repeats this pair of calls. Its transitions have zero weight.
- Player 1 owns all three nodes of module $A_1$: the entry, the loop vertex and the single exit. The entry leads to the loop vertex. There player 1 can loop with weight $(\mathbf 0_k,\mathbf 0_k,+1,-1)$ or go to the exit. The entry and exit edges have zero weight.
- Module $A_2$ has an entry, a copy of $G$ with the original ownership, a player-1 vertex $v^*$ and a single exit. The entry edge to $v_0$ has weight $(\nu,-\nu,0,0)$. A copied edge $e$ has weight $(w(e),-w(e),-1,+1)$. Each player-1 vertex of $G$ also has a zero-weight edge to $v^*$. There player 1 can loop with weight $(\mathbf 0_k,\mathbf 0_k,-1,+1)$ or go to the exit with zero weight.

Neither $A_1$ nor $A_2$ calls another module.

## Depends on

- [Zero reachability at a player-1 vertex in an integer-vector game](integer-vector-zero-reachability.md)
- [Vector-weighted recursive game graphs](vector-weighted-recursive-game-graphs.md)

## Proof depends on

None.

## Sources

- K. Chatterjee and Y. Velner, [“Hyperplane separation technique for multidimensional mean-payoff games”](https://doi.org/10.1016/j.jcss.2017.04.005), *Journal of Computer and System Sciences* 88 (2017), 236–259. [arXiv:1210.3141v2](https://arxiv.org/abs/1210.3141v2), §4.1, construction after Lemma 16, Figures 9–11; the strategy at $v^*$ is specified in the proof of Lemma 18.
