# Almost-sure coBüchi winning is undecidable in deterministic one-sided games

Given a finite turn-based game with deterministic transitions, an initial state $s_*$ and a set $T$ of states, there is no algorithm deciding whether player 1 has a randomized observation-based strategy that makes the play **eventually stay in $T$** with probability $1$ against every randomized observation-based strategy of player 2. Player 2 observes the state exactly; player 1 observes only its block in a partition and remembers their own actions. The problem remains undecidable when $T$ is a union of player 1's observation blocks.

## Proof sketch

Chatterjee, Doyen, Gimbert and Henzinger start with almost-sure coBüchi winning in a finite POMDP: player 2 has just one action, so can be given complete observation. Their reduction replaces probabilistic transitions by deterministic turns. It preserves the existence of a strategy attaining probability $1$, not just the supremum of the probabilities a player can guarantee.

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Turn-based games](plays-strategies-and-winning/turn-based.md)
- [Deterministic transitions](plays-strategies-and-winning/deterministic.md)
- [Complete observation for player 2](plays-strategies-and-winning/complete-observation-2.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Observation-based strategies of player 2](plays-strategies-and-winning/observation-based-2.md)
- [coBüchi objectives](plays-strategies-and-winning/co-buchi.md)
- [Visibility for player 1](plays-strategies-and-winning/visible.md)
- [Almost-sure winning](plays-strategies-and-winning/almost-sure-winning.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Almost-sure coBüchi winning in POMDPs is undecidable](almost-sure-cobuchi-pomdps.md)
- [Eliminating probabilistic transitions in one-sided games](eliminating-probabilistic-transitions.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, [“Randomness for free”](https://doi.org/10.1016/j.ic.2015.06.003), *Information and Computation* 245 (2015), 3–16. [arXiv:1006.0673v3](https://arxiv.org/abs/1006.0673v3), §4, Corollary 2 (coBüchi clause) and its preceding paragraph; §2 for strategies and objectives.
