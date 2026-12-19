# Multidimensional payoff games

Games whose payoff is a vector of mean or total payoffs, including robust and modular variants, and the undecidability of deciding their winner.

## Mean payoff under modular strategies

A recursive game models procedure calls. Its configurations form a global game graph isomorphic to a pushdown game graph computable in polynomial time. A modular strategy sees less than a strategy on that global graph: it can use the history of the current invocation, not the history of the whole play.

- [Vector-weighted recursive game graphs](vector-weighted-recursive-game-graphs.md)
- [Winning modular strategies for vector mean payoff](winning-modular-vector-mean-payoff.md)

The reduction starts with a finite game on integer vectors. Its target is not just the origin: the play must reach the origin **at a vertex owned by player 1**.

- [Zero reachability at a player-1 vertex in an integer-vector game](integer-vector-zero-reachability.md)
- [From nonnegative counters to integer-vector reachability](nonnegative-to-integer-reachability.md)
- [Zero reachability at a player-1 vertex is undecidable in two dimensions](two-dimensional-zero-reachability-undecidable.md)

One module makes the calls, one counts loops, and one plays the reachability game. The last two weight coordinates keep track of time, while pairs of opposite coordinates record the reachability vector.

- [The three-module game for integer-vector reachability](three-module-reachability-construction.md)
- [Two ways to lose a clock coordinate in the three-module game](clock-coordinates-force-progress.md)
- [A reachability loss rules out a modular mean-payoff win](reachability-loss-rules-out-modular-win.md)
- [A reachability win gives a modular mean-payoff win](reachability-win-gives-modular-win.md)
- [Undecidability of six-dimensional modular mean-payoff games](six-dimensional-modular-mean-payoff-undecidable.md)

One dimension is different. The modular winning-strategy problem is NP-complete in general and remains NP-hard even with two modules and weights in $\{0,-1\}$. It has a polynomial-time algorithm when the number of modules, the total number of exits and the maximum absolute weight are all bounded by constants.

## Other multidimensional objectives

- [Multidimensional total-payoff games are undecidable](multidimensional-total-payoff-games-are-undecidable.md)
- [Robust multidimensional mean-payoff games are undecidable](robust-multidimensional-mean-payoff-games.md)

## Sources

- K. Chatterjee and Y. Velner, [“Hyperplane separation technique for multidimensional mean-payoff games”](https://doi.org/10.1016/j.jcss.2017.04.005), *Journal of Computer and System Sciences* 88 (2017), 236–259; [arXiv:1210.3141v2](https://arxiv.org/abs/1210.3141v2), §§2 and 4 (global configurations and modular strategies), §4.1 (Figures 9–11, Observation 1, Lemmas 16–18 and Theorem 4), §§4.2–4.3 (Theorems 5 and 7). For the pushdown correspondence, §4 cites R. Alur, S. La Torre and P. Madhusudan, “Modular strategies for recursive game graphs”, *Theoretical Computer Science* 354 (2006), 230–249. For one-dimensional NP-completeness, §1 credits K. Chatterjee and Y. Velner, “Mean-payoff pushdown games”, *LICS 2012*.
