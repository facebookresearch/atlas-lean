# Undecidability of 0-optimal equilibrium existence

No algorithm decides the following problem for all inputs. The input is a finite deterministic
three-player concurrent game with an initial state and nonnegative rational terminal rewards,
with largest terminal reward $1$ for player $0$. A play that never reaches a terminal state
pays zero to every player. Does the game have a Nash equilibrium from the initial state in
which player $0$ has expected reward $1$? Each player's strategy may randomize independently
after any history of visited states; neither the equilibrium strategies nor the unilateral
deviations are restricted to finite memory.

## Depends on

- [A 0-optimal Nash equilibrium](zero-optimality.md)
- [Rational terminal rewards](../concurrent-terminal-reward-game-model/has-rational-rewards.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Simulating a two-counter machine by a three-player game](counter-machine-simulation.md)
- [Universality and undecidable halting for two-counter machines](../../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- P. Bouyer, N. Markey and D. Stan, [*Mixed Nash Equilibria in Concurrent Terminal-Reward Games*](https://doi.org/10.4230/LIPIcs.FSTTCS.2014.351), FSTTCS 2014, §2, Definitions 1–4 (pp. 353–355); §3.4, normalization (p. 357); §6, Figure 9, Proposition 12 and Theorem 13 (p. 360).
