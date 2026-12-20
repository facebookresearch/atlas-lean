# Games of repeating values

In a game of repeating values, the environment and the system take turns choosing values for their variables. A temporal formula specifies which infinite plays the system wins. Winning-strategy existence is decidable for the [single-sided game with non-nested past obligations](single-sided-lrv-past-decidable.md). Section 7 of Figueira, Majumdar and Praveen also gives decidability for past equality obligations whose nested formulas use only past temporal operators.

For future obligations, Theorem 6.1 of [the same paper](https://arxiv.org/pdf/1802.07435v7) states undecidability with one environment Boolean and three system data variables. Its proposed [reduction](future-game-reachability-reduction.md) starts from the undecidable reachability problem for [two-counter machines](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): a decision procedure for the game's winning-strategy problem would decide whether the machine reaches its target. The authors left the case of fewer than three system data variables open in 2020.

- [Game Formula](game-formula.md)
- [Code Formula](code-formula.md)
- [Past Fragment](past-fragment.md)
- [Environment Booleans Only](environment-booleans-only.md)
- [Single sided lrv past decidable](single-sided-lrv-past-decidable.md)
- [The logic of repeating values and its games](logic-of-repeating-values-and-its-games.md)
- [Two-position encoding of counter instructions](two-position-counter-instructions.md)
- [An increment matches at most one later decrement](unique-future-decrement-match.md)
- [Boolean guards for challenging counter instructions](counter-challenge-guards.md)
- [Reachability reduction for single-sided future games of repeating values](future-game-reachability-reduction.md)
- [Games of repeating values with past obligations are undecidable](games-of-repeating-values-with-past-obligations.md)
