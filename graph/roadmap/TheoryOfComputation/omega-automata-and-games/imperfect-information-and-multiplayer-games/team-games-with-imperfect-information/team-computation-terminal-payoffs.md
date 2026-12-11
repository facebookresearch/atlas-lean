# Comparing the terminal payoffs in team computation games

Consider two rules for the terminal configurations of the [bounded-tape team computation game](bounded-tape-team-computation-game.md). In the boxed game of Demaine and Hearn, the universal player wins when the machine accepts and loses when it rejects. In the simulation in Coulombe and Lynch's Lemma 7, accepting machine states correspond to existential wins and rejecting states to universal wins.

The proof obligation is to give an effective translation from games with the first rule to games with the second and verify that the existential team can force a win before translation if and only if it can force a win afterwards. The comparison must preserve the players' information: each existential strategy is based on that player's own observations. Under either rule a play that never reaches a terminal outcome is not an existential win.

## Depends on

- [The bounded-tape team computation game](bounded-tape-team-computation-game.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- E. D. Demaine and R. A. Hearn, [“Constraint Logic: A Uniform Framework for Modeling Computation as Games”](https://doi.org/10.1109/CCC.2008.35), CCC 2008, §7.2, boxed *Team Computation Game*, step 2 of the universal player's turn.
- M. J. Coulombe and J. Lynch, [“Cooperating in Video Games? Impossible! Undecidability of Team Multiplayer Games”](https://doi.org/10.4230/LIPIcs.FUN.2018.14), FUN 2018, LIPIcs 100, Appendix A, proof of Lemma 7, pp. 14:15–14:16 (the terminal states in the computation-game-to-DFA simulation).
