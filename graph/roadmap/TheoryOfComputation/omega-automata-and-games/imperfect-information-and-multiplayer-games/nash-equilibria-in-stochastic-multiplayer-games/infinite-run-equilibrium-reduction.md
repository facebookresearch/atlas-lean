# An infinite computation is equivalent to an almost-sure winning equilibrium

From a finite deterministic two-counter machine $M$, started in its initial state with both counters zero, one can effectively construct a ten-player simple stochastic multiplayer game with an initial vertex such that the following are equivalent:

1. The computation of $M$ is infinite.
2. The game has a pure Nash equilibrium in which player $0$ reaches a winning terminal vertex with probability one.
3. The game has a Nash equilibrium, allowing randomized strategies, in which player $0$ reaches a winning terminal vertex with probability one.

In both equilibrium conditions a player may deviate to any history-dependent strategy. The equivalence concerns the game produced by the reduction, not all games.

## Proof sketch

The construction uses the [two-counter simulation game](two-counter-simulation-game.md), taking the machine in the form where the target of a zero branch has at most one outgoing transition. Given an infinite computation, player $1$ follows its instructions. Player $0$ uses the fair loop in a counter gadget to reach the gray vertex with probability $2^{-k}$ when the simulated counter has value $k$. These choices require no randomization by the players. The monitors continue on the prescribed instruction sequence and quit after an incompatible history. A counter gadget is reached almost surely, so player $0$ wins almost surely. The counter-update recurrence gives stability; no monitor gains by quitting, and the response to an incompatible instruction prevents player $1$ from gaining by deviating.

Conversely, suppose player $0$ wins almost surely in an equilibrium. If player $1$ mixes at a reached test, the zero branch gives player $1$ conditional payoff at least $1/4$ and the decrement branch gives at most $1/6$. Choosing the better branch would be profitable. Thus the profile is safe. The monitors' quit options force stability: their conditional winning probabilities sum to $1/2$, and neither monitor can receive less than its quit payoff ($1/3$ or $1/6$). The recurrence now recovers the two counter values from the gray-vertex probabilities at every stage. The successive positive-probability stage histories encode a legal computation starting from zero that never halts. This does not say that a sampled play avoids the terminal vertices.

## Depends on

- [Two-register Minsky programs and their steps](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Simple stochastic games, pure profiles and Nash equilibria](stochastic-multiplayer-games-and-the-constrained.md)

## Proof depends on

- [The zero-branch normal-form step for two-counter machines](zero-branch-normalization.md)
- [The ten-player game for a two-counter machine](two-counter-simulation-game.md)
- [Stability of a safe profile](safe-profile-stability.md)
- [Stability is equivalent to the counter-update recurrence](stability-counter-update-recurrence.md)

## Sources

- M. Ummels and D. Wojtczak, [“The complexity of Nash equilibria in stochastic multiplayer games”](https://arxiv.org/pdf/1109.4017v2#page=27), *Logical Methods in Computer Science* 7(3:20), 2011, §4.3, proof of Theorem 4.9: construction and normal-form convention on pp. 27–28; equivalence (1)–(3) on pp. 29–31, using Lemma 4.10.
