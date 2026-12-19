# Undecidability of unconstrained three-player Nash equilibrium existence

There is no algorithm that, given a finite deterministic concurrent game with exactly three
players, an initial state and rational terminal rewards, decides whether the game has a Nash
equilibrium from that state. The players choose simultaneous actions and may randomize
independently as a function of the whole sequence of visited states, without observing the
action profile. Each player receives the reward at the terminal state reached, or zero on a
play that never reaches one. Terminal rewards may be negative. There is no prescribed payoff:
the question asks only whether a profile exists from which no unilateral strategy change can
increase the deviating player's expected reward.

## Depends on

- [Concurrent terminal-reward games with state-based strategies](../concurrent-terminal-reward-games-with-state-based.md)
- [Rational terminal rewards](../concurrent-terminal-reward-game-model/has-rational-rewards.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of 0-optimal equilibrium existence](constrained-existence.md)
- [Removing the 0-optimality constraint](removing-zero-optimality.md)

## Sources

- P. Bouyer, N. Markey and D. Stan, [*Mixed Nash Equilibria in Concurrent Terminal-Reward Games*](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351), FSTTCS 2014, §2, Definitions 1–4 (pp. 353–355); §6, Theorem 13 and Corollary 14 (pp. 360–361).
- P. Bouyer, N. Markey and D. Stan, [*Stochastic Equilibria under Imprecise Deviations in Terminal-Reward Concurrent Games*](https://doi.org/10.4204/EPTCS.226.5), EPTCS 226 (2016), [open text](https://arxiv.org/pdf/1609.04089v1), §2.3, Theorem 5 (pp. 65–66).
