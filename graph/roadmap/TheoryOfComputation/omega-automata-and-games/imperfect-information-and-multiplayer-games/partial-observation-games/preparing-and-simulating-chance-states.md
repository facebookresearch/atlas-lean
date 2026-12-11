# Preparing and simulating chance states

The proof of the deterministic simulation for one-sided turn-based games has three ingredients. An expansion should give the constructions and the strategy comparisons for each, keeping the observation partition of the partially informed player explicit.

1. **Separate interaction from chance.** In the normal form of §3.1, the two sorts of states alternate: an action choice determines a single chance state, and the distribution from that chance state back to action states is independent of the actions there. Theorem 2 preserves observation and turn-based restrictions as well as thresholds.
2. **Use a common set of indices.** For rational transition probabilities the proof of Theorem 3 takes a common denominator $n$ such that every chance-state probability is a multiple of $1/n$. A successor of probability $p$ occupies $np$ of the $n$ positions. The same index set is used at every chance state, including indistinguishable states.
3. **Compare strategies through the hidden index choice.** In §3.3 the two players choose indices in succession, with the first choice hidden from the second player. A full expansion should specify the game and the lifted objective, and give both directions of the threshold comparison against observation-based opposing strategies, as in the proof of Theorem 5.

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Turn-based games](plays-strategies-and-winning/turn-based.md)
- [Deterministic transitions](plays-strategies-and-winning/deterministic.md)
- [Complete observation for player 2](plays-strategies-and-winning/complete-observation-2.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Observation-based strategies of player 2](plays-strategies-and-winning/observation-based-2.md)
- [Probability laws of plays](plays-strategies-and-winning/play-law-2.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, [“Randomness for free”](https://doi.org/10.1016/j.ic.2015.06.003), *Information and Computation* 245 (2015), 3–16. [arXiv:1006.0673v3](https://arxiv.org/abs/1006.0673v3), §3.1, Theorems 2–3 and the construction of the successor tuple; §3.3, Theorem 5, referring back to the strategy comparisons of §3.2.
