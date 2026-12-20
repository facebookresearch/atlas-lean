# Simulating team computation games by team DFA games

Coulombe and Lynch start with a bounded-tape team computation game and encode it as a [team DFA game without communication](the-team-dfa-game-and-its-communication-variant.md). Their simulation sends accepting machine states to the existential team's winning states and rejecting machine states to the universal player's winning states.

The DFA stores a bounded-tape configuration and input counters. It starts after the first block of machine steps, or at termination if that comes first. It collects the players' moves, taking the existential players' options in binary over several rounds and ignoring intervening universal inputs. Once it has the moves, it simulates the next block of machine steps, stopping early at termination.

For an instance $I$ of [Demaine and Hearn's boxed game](bounded-tape-team-computation-game.md), the obligation is to give a computable translation to a DFA game $D$ such that the existential team has a forced win on $I$ if and only if it has one on $D$. This includes reconciling the terminal rules and verifying the binary input protocol and the information each player receives. The reverse translation, from a DFA game to a computation game, is not needed here.

## Depends on

- [The bounded-tape team computation game](bounded-tape-team-computation-game.md)
- [The team DFA game and its communication variant](the-team-dfa-game-and-its-communication-variant.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Comparing the terminal payoffs in team computation games](team-computation-terminal-payoffs.md)

## Sources

- M. J. Coulombe and J. Lynch, [“Cooperating in Video Games? Impossible! Undecidability of Team Multiplayer Games”](https://doi.org/10.4230/LIPIcs.FUN.2018.14), FUN 2018, LIPIcs 100, §3, Definition 1, and Appendix A, Lemma 7, the direction beginning with an instance of the team computation game, pp. 14:15–14:16.
- E. D. Demaine and R. A. Hearn, [“Constraint Logic: A Uniform Framework for Modeling Computation as Games”](https://doi.org/10.1109/CCC.2008.35), CCC 2008, §7.2, boxed *Team Computation Game*.
