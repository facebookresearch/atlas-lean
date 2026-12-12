# Proof obligation: finiteness from zero under the guarded zero-test convention

The input to $0$-Finite-Reach is a lossy counter machine $M$ and a location $\ell_0$. The question is whether the reachability set of $\langle\ell_0,(0,\ldots,0)\rangle$ is finite.

## Expansion

Appendix A.2 starts from finiteness for an arbitrary initial configuration and prefixes a path of increments to initialize the counters. The transfer to a zero start needs justification for the precise step convention in §4: on a zero test the tested counter must already be zero before the step. The outstanding obligation is to establish the undecidability transfer for this convention, not merely for a model that allows a loss before testing.

## Depends on

- [Reachability from zero in a lossy counter machine](zero-start-reachability-set.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finiteness of reachability sets from a given configuration](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/finiteness-for-lossy-counter-machines-sigma01-complete.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4, step convention and Lemma 3, p. 18:5; Appendix A.2, pp. 18:18–18:19 (proposed initialization from zero).
