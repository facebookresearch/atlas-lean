# Weak parity is undecidable when player A can lose messages

In a perfect-information A-LCS game, only player $A$ may discard messages. Given the game, a control-state rank function with values in $\{1,2,3\}$, and a starting control state with all channels empty, it is undecidable whether $A$ has a strategy such that, for every strategy of $B$, the minimum rank along the entire resulting play is even.

## Depends on

- [Perfect-information channel games with one-sided losses](one-sided-loss-game.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Infinite lossy computations from some initial channel contents](infinite-computation.md)
- [The three-rank simulation of an infinite channel computation](three-rank-simulation.md)

## Sources

- P. A. Abdulla, A. Bouajjani and J. d’Orso, [“Monotonic and Downward Closed Games”](https://user.it.uu.se/~parosha/publications/papers/jlc08.pdf), *Journal of Logic and Computation* 18 (2008), §8, Theorem 8.1 and its empty-channel, three-rank construction, pp. 165–167.
