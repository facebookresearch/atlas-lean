# Zero reachability at a player-1 vertex is undecidable in two dimensions

There is no algorithm that, given a finite turn-based game with edge weights in $\mathbb Z^2$, an initial vector $\nu\in\mathbb Z^2$ and a starting vertex, decides whether player 1 has a winning strategy for zero reachability. Winning means that against every strategy of player 2 some prefix ends at a player-1 vertex where $\nu$ plus the sum of the edge weights is $(0,0)$. Negative intermediate coordinate values are allowed.

## Depends on

- [Zero reachability at a player-1 vertex in an integer-vector game](integer-vector-zero-reachability.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [From nonnegative counters to integer-vector reachability](nonnegative-to-integer-reachability.md)

## Sources

- K. Chatterjee and Y. Velner, [“Hyperplane separation technique for multidimensional mean-payoff games”](https://doi.org/10.1016/j.jcss.2017.04.005), *Journal of Computer and System Sciences* 88 (2017), 236–259. [arXiv:1210.3141v2](https://arxiv.org/abs/1210.3141v2), §4.1, Lemma 16.
