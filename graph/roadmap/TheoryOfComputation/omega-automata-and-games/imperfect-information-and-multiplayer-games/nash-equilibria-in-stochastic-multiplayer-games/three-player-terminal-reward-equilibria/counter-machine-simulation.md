# Simulating a two-counter machine by a three-player game

Let $M$ be a two-counter machine with initial control state $q_0$. Its configurations consist of
a control state and two nonnegative integer counters. From $M$, Bouyer, Markey and Stan
construct a finite deterministic three-player concurrent game $G_M$ with nonnegative rational
terminal rewards. The following are equivalent:

- There is an infinite sequence of configurations starting at $(q_0,0,0)$ in which every
  configuration is followed by the result of an enabled instruction of $M$. If no instruction
  is enabled, the computation ends; repeating that halted configuration does not extend it.
- From the entry state of $G_M$ there is a Nash equilibrium in state-history strategies in which
  player $0$'s expected payoff is $1$, that player's largest terminal reward.

## Depends on

- [Counter-machine states](../../../../equivalence-of-models/counter-machines/counter-state.md)
- [A 0-optimal Nash equilibrium](zero-optimality.md)
- [Rational terminal rewards](../concurrent-terminal-reward-game-model/has-rational-rewards.md)

## Proof depends on

- [Nash equilibria after enabled continuations](enabled-continuations.md)

## Expansion

Separate the rescaling game of Figure 6 from the comparison game of Figure 7 and the two
counting modules of Figure 8 (Lemma 11). Their payoff specifications feed different instruction
modules: Figure 9 treats increment, decrement, zero test and nonzero test separately. The final
assembly must link those modules to both directions of the correspondence in Proposition 12.

## Sources

- P. Bouyer, N. Markey and D. Stan, [*Mixed Nash Equilibria in Concurrent Terminal-Reward Games*](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351), FSTTCS 2014, §§4–5, Figures 6–8 and Lemma 11 (pp. 357–359); §6, Figure 9 and Proposition 12 (p. 360).
- The same authors, [*Mixed Nash Equilibria in Concurrent Games*](https://people.irisa.fr/Nicolas.Markey/PDF/MyPapers/fsttcs2014-BMS-long.pdf), research report LSV-14-11, version 2 (April 2018), Appendix D: transition relation (p. 26) and the zero-counter initial configuration in the proof of Proposition 29 (p. 28).
