# Finiteness of lossy reachability from zero is undecidable

Given a lossy counter machine $M$ and a location $\ell_0$, it is undecidable whether the reachability set of $\langle\ell_0,(0,\ldots,0)\rangle$ is finite. The location is part of the input; all counters start at zero.

## Depends on

- [Reachability from zero in a lossy counter machine](zero-start-reachability-set.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finiteness of reachability sets from a given configuration](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/finiteness-for-lossy-counter-machines-sigma01-complete.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4, Lemma 3, p. 18:5; Appendix A.2, pp. 18:18–18:19 (reduction from finiteness for an arbitrary initial configuration).
