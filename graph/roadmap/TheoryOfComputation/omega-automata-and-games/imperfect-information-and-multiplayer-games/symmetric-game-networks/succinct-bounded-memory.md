# Constrained bounded-memory equilibrium existence in succinct networks is EXPSPACE-complete

For a succinct symmetric game network with LTL objectives, the population $n$ is supplied in binary: the question is about the single instantiated game at that size, not existence at some size. From its prescribed initial configuration, decide whether there is a symmetric pure Nash equilibrium satisfying the prescribed winner and loser constraints. With memoryless candidate strategies this problem is EXPSPACE-complete. It remains EXPSPACE-complete when the candidate may use up to a supplied positive number $m$ of memory states, even if $m$ is in binary.

The input uses the compact neighbor, observation and objective templates, rather than explicit tables of indistinguishable pairs of global configurations.

## Proof sketch

For hardness the authors use the tape-ring simulation with one player per cell of an exponential-space machine: a binary player count describes an exponentially long tape. The upper bound does not store a strategy on the entire product of local arenas. It guesses the common policy on information sets, described by neighbor states and state counts, and tests outcomes and unilateral deviations on the fly. For bounded memory the guessed policy also keeps track of the memory state.

## Depends on

- [Succinct symmetric game networks](succinct-network.md)
- [Symmetric pure Nash equilibrium from a configuration](symmetric-equilibrium.md)
- [The class EXPSPACE](../../../complexity-classes/time-and-space-complexity-classes/expspace.md)
- [Polynomial-time many-one reducibility](../../../complexity-classes/polynomial-time-on-single-tape-machines/polytime-many-one.md)

## Proof depends on

- [A symmetric strategy profile is determined by one player’s policy](one-player-policy.md)
- [Halting and positive symmetric equilibria on some tape ring](positive-tape-rings.md)
- [Vardi–Wolper translation with an exponential state bound](../../../../Logic/temporal-logic/model-checking-for-linear-temporal-logic/exists-buchi-card-le.md)

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, §5.2, Theorem 33 and Remark 34; §4.3 for the deviation test.
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, §3, Theorem 14 and its bounded-memory algorithm.
