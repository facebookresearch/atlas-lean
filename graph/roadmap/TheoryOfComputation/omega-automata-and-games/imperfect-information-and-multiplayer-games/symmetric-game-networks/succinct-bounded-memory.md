# Encoding the bounded-memory equilibrium problem for succinct networks

A succinct network, one binary population $n$, an initial-configuration description and winner and loser constraints specify a question about a **single** game. The candidate is a symmetric pure equilibrium, either memoryless or using at most a supplied positive number $m$ of memory states; $m$ may be given in binary. In their succinct setting, Bouyer, Markey and Vester state EXPSPACE-completeness for constrained memoryless existence (Theorem 33) and the same bound with bounded memory (Remark 34).

To formulate the encoded decision problem, specify finite descriptions, their lengths and the cost of evaluating each at the given size. In particular, account for the neighbor functions, the observation test on neighbor states and state counts, LTL atoms and their constants, the representation of symmetry and the winner and loser constraints. For the source’s ordered initial-state rules, this includes the predicates that select $\gamma_n(i)$ from binary $n$ and a player index $i$. The reported space bound is not a bound for an arbitrary function $n\mapsto\gamma_n$.

## Proof sketch

The lower-bound construction uses a player for each tape cell of an exponential-space machine; a binary population specifies the tape length. For the upper bound the authors count possible observations using the $k$ named neighbors and the vector of state counts. They guess a common policy on information sets (with memory in the bounded case), then test outcomes and possible deviations on the fly. The latter test needs a path induced by a legal observation-based deviator, not just a satisfying path after the other players’ strategies are fixed.

## Depends on

- [Succinct symmetric game networks](succinct-network.md)
- [Symmetric pure Nash equilibrium from a configuration](symmetric-equilibrium.md)
- [The class EXPSPACE](../../../complexity-classes/time-and-space-complexity-classes/expspace.md)
- [Polynomial-time many-one reducibility](../../../complexity-classes/polynomial-time-on-single-tape-machines/polytime-many-one.md)

## Proof depends on

- [Realizable unilateral deviations in the equilibrium test](realizable-unilateral-deviations.md)
- [A symmetric strategy profile is determined by one player’s policy](one-player-policy.md)
- [Halting and positive symmetric equilibria on some tape ring](positive-tape-rings.md)
- [Vardi–Wolper translation with an exponential state bound](../../../../Logic/temporal-logic/model-checking-for-linear-temporal-logic/exists-buchi-card-le.md)

## Sources

- P. Bouyer, N. Markey and S. Vester, [“Nash equilibria in symmetric graph games with partial observation”](https://doi.org/10.1016/j.ic.2016.10.010), *Information and Computation* 254 (2017), 238–258, §5.2, Theorem 33 and Remark 34; §4.3 for the deviation test.
- P. Bouyer, N. Markey and S. Vester, [“Nash Equilibria in Symmetric Games with Partial Observation”](https://doi.org/10.4204/EPTCS.146.7), *SR 2014*, EPTCS 146, 49–55, §3, Theorem 14 and its bounded-memory algorithm.
