# Winning modular strategies for vector mean payoff

In a recursive game with $d$ integer weight coordinates, a strategy for player 1 is *modular* if it gives one local strategy per module. At a choice it uses only the local history of the current invocation, from its entry up to that choice. It retains the caller's own history across a completed call, including its return, but not the moves made inside the callee. A fresh invocation starts fresh: neither the calling context nor earlier invocations are visible to the local strategy.

A modular strategy is *winning for vector mean payoff* if, for **every** strategy of player 2, the play from the initial entry has nonnegative lower mean payoff in **each** coordinate. Thus if $w_{j,i}$ is the weight in coordinate $i$ of the $j$th transition of the play, the condition is

$$
\liminf_{t\to\infty}\frac{1}{t}\sum_{j=0}^{t-1} w_{j,i}\ \ge 0
\qquad (1\le i\le d).
$$

Player 2 may use the entire play history; only player 1 is restricted to modular strategies.

## Depends on

- [Vector-weighted recursive game graphs](vector-weighted-recursive-game-graphs.md)
- [Modular games on recursive game graphs](../../infinite-state-games/modular-games-on-recursive-game-graphs/modular-games-on-recursive-game-graphs.md)
- [Classical quantitative objectives](../classical-quantitative-objectives.md)

## Proof depends on

None.

## Sources

- K. Chatterjee and Y. Velner, [“Hyperplane separation technique for multidimensional mean-payoff games”](https://doi.org/10.1016/j.jcss.2017.04.005), *Journal of Computer and System Sciences* 88 (2017), 236–259. [arXiv:1210.3141v2](https://arxiv.org/abs/1210.3141v2), §2, “Multidimensional mean-payoff objectives” and Remark 1; §4, “Configurations, paths and local history”, “Plays, strategies and modular strategies” and “Mean-payoff objectives and winning modular strategies”.
