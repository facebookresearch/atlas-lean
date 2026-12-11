# Checking computation histories with private requests

The proof of Theorem 7 of Demaine and Hearn starts from the question of whether a Turing machine $M$ accepts the empty input. In their construction for the [team computation game](bounded-tape-team-computation-game.md), each existential player supplies symbols of two computation histories of $M$. On every round the universal player privately selects one of the two histories for each player. A player therefore knows which of its own histories to advance, but not which history its teammate is advancing. The verifier compares symbols of histories that are aligned, or that are offset by one configuration, without storing an entire history.

To establish undecidability for this game, the starting point must be the undecidability of acceptance on the empty input, not mere termination. The remaining obligation is to give the effective construction of the verifier from $M$ and prove both directions with the game's terminal payoffs: a pair of strategies using only the players' respective observations must force an existential win exactly when $M$ accepts the empty input.

## Depends on

- [The bounded-tape team computation game](bounded-tape-team-computation-game.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- E. D. Demaine and R. A. Hearn, [“Constraint Logic: A Uniform Framework for Modeling Computation as Games”](https://doi.org/10.1109/CCC.2008.35), CCC 2008, pp. 149–162, §7.2, boxed *Team Computation Game* and proof of Theorem 7, including notes 8 and 9 ([authors' PDF](https://erikdemaine.org/papers/CL_Complexity2008/paper.pdf)).
