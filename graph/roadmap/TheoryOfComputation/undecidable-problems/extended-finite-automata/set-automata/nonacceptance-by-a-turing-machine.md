# Nonacceptance by a Turing machine is not recognizable

Let $A_{\mathrm{TM}}$ consist of encodings $\langle M,w\rangle$ of a Turing machine and an input word that it accepts. Its complement is not Turing-recognizable. In particular, even on valid pairs, no machine accepts exactly those for which $M$ rejects $w$ or runs forever on $w$.

## Proof idea

Simulation recognizes acceptance. If a second machine recognized nonacceptance, one could run both simulations in parallel on a valid pair until one accepts, deciding whether the first machine accepts its input. Sipser’s diagonal contradiction rules this out: such a decider would allow a machine to accept the description of a machine exactly when that machine does not accept its own description. Applying it to its own description is impossible.

## Depends on

- [Configurations of a one-tape Turing recognizer](configurations-of-a-turing-recognizer.md)

## Proof depends on

- [Universal simulation recognizes Turing-machine acceptance](universal-simulation-recognizes-acceptance.md)

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 2nd ed., Thomson Course Technology, 2006, §4.2, Theorem 4.11 (simulation and diagonalization) and Corollary 4.23 (nonrecognizability of the complement).
