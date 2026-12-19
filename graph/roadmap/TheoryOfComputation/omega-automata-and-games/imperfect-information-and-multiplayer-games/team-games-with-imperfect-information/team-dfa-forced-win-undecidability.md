# Undecidability of forcing an existential win in a team DFA game

No algorithm, given a binary deterministic finite automaton $D$ with a start state and disjoint winning sets $F_\exists$ and $F_\forall$, decides whether the existential team has a forced win in the [team DFA game](the-team-dfa-game-and-its-communication-variant.md) on $D$ without communication.

A win is tested at the start of each round. If neither winning set has been reached at that check, the universal player, who sees the state, inputs two bits $b_0,b_1$. The existential players then input bits $m_0,m_1$ in order. Player $i$ learns $b_i$ but sees neither $b_{1-i}$ nor $m_{1-i}$; the universal player sees both moves. The question is whether there is a pair of strategies, each based on its player's own history, such that **every** play against the pair reaches $F_\exists$ at a round-start check before $F_\forall$. A play that goes on forever is not an existential win.

## Depends on

- [The team DFA game and its communication variant](the-team-dfa-game-and-its-communication-variant.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Checking computation histories with private requests](private-computation-history-checks.md)
- [Simulating team computation games by team DFA games](team-computation-game-to-dfa.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof idea

In the simulation in Coulombe and Lynch's Lemma 7, accepting machine states become existential wins and rejecting states become universal wins. Their Corollary 8 argues that a decider for the DFA game would then decide the forced-win problem for that computation game. Applying the argument to Demaine and Hearn's boxed game, in which acceptance wins for the universal player, requires a [separate proof that the two payoff conventions can be related while preserving existential forced wins](team-computation-terminal-payoffs.md).

The DFA game simplifies a bounded-tape game in the tradition of Peterson and Reif's work on multiple-person alternation. The DFA itself has only finitely many states; the players have different information about a play, and their strategies are not restricted to a fixed number of rounds of history. The later communication results use this no-communication theorem as their starting point.

## Sources

- E. D. Demaine and R. A. Hearn, [“Constraint Logic: A Uniform Framework for Modeling Computation as Games”](https://doi.org/10.1109/CCC.2008.35), CCC 2008, §7.2, boxed *Team Computation Game*, step 2 of the universal player's turn (terminal payoffs).
- M. J. Coulombe and J. Lynch, [“Cooperating in Video Games? Impossible! Undecidability of Team Multiplayer Games”](https://doi.org/10.4230/LIPIcs.FUN.2018.14), FUN 2018, LIPIcs 100, §1 (background), §3, Definition 1, and Appendix A, Lemma 7 and Corollary 8, pp. 14:15–14:16. Journal version: *Theoretical Computer Science* 839 (2020), pp. 30–40, [doi:10.1016/j.tcs.2020.05.028](https://doi.org/10.1016/j.tcs.2020.05.028).
- M. Coulombe and J. Lynch, [“Characterizing the Decidability of Finite State Automata Team Games with Communication”](https://doi.org/10.4204/EPTCS.370.14), GandALF 2022, EPTCS 370, pp. 213–228: §1.1, Definition 1 and Theorem 1 (restatement), and the opening of §2 (use in reductions); [arXiv:2209.10324v1](https://arxiv.org/abs/2209.10324v1).
