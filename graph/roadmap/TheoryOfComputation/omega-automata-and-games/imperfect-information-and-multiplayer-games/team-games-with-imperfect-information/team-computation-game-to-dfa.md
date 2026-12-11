# Simulating team computation games by team DFA games

The direction needed for undecidability starts with an instance $I$ of the [bounded-tape team computation game](bounded-tape-team-computation-game.md) and aims to construct an instance $D$ of the [team DFA game without communication](the-team-dfa-game-and-its-communication-variant.md). Coulombe and Lynch's simulation stores a bounded-tape machine configuration and input counters in the DFA state. It starts after the first block of machine steps (or at termination, if earlier). It then collects the players' moves, receiving the existential players' option symbols in binary over several rounds and ignoring intervening universal inputs. Once it has those moves, it simulates the next block of machine steps, stopping early at termination.

The proof obligation is to specify a computable translation $I\mapsto D$ and verify that the existential team has a forced win on $I$ if and only if it has one on $D$. This requires checking the binary input protocol for the finite move set, the information available to each player, and the winner at each terminal configuration. A translation from DFA games to computation games is not what this direction requires.

## Depends on

- [The bounded-tape team computation game](bounded-tape-team-computation-game.md)
- [The team DFA game and its communication variant](the-team-dfa-game-and-its-communication-variant.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Sources

- M. J. Coulombe and J. Lynch, [“Cooperating in Video Games? Impossible! Undecidability of Team Multiplayer Games”](https://doi.org/10.4230/LIPIcs.FUN.2018.14), FUN 2018, LIPIcs 100, §3, Definition 1, and Appendix A, Lemma 7, the direction beginning with an instance of the team computation game, pp. 14:15–14:16.
- E. D. Demaine and R. A. Hearn, [“Constraint Logic: A Uniform Framework for Modeling Computation as Games”](https://doi.org/10.1109/CCC.2008.35), CCC 2008, §7.2, boxed *Team Computation Game*.
