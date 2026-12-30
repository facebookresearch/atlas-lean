# Acceptance of two-counter machines is undecidable

No algorithm decides whether a two-counter machine with zero tests can reach a final state with both counters zero when started with both counters zero.

**Lemma.** There is no algorithm that decides, given a [two-counter machine](two-counter-machines-with-zero-tests.md) $\mathcal M = (Q, q_0, Q_f, T)$ by finite data as on that page, whether $\mathcal M$ accepts, that is, whether from $(q_0, 0, 0)$ it can reach a configuration $(q_f, 0, 0)$ with $q_f \in Q_f$.

## Depends on

- [Two-counter machines with zero tests and their acceptance](two-counter-machines-with-zero-tests.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Expansion

This node is still to be broken down. A good expansion adds the reduction from the halting problem of [two-counter machines started with zero counters](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) to acceptance in the sense of [two-counter machines with zero tests](two-counter-machines-with-zero-tests.md), as a lemma with its proof.

## Sources

- L. Herrmann and J. Osterholzer, "Non-Global Parikh Tree Automata", in *Proceedings of the 14th International Workshop on Non-Classical Models of Automata and Applications (NCMA 2024)*, Electronic Proceedings in Theoretical Computer Science 407, 2024, pp. 100–117, doi:[10.4204/EPTCS.407.8](https://doi.org/10.4204/EPTCS.407.8); read as arXiv:2409.06973v1, whose numbering and pages are used here: the model and its acceptance condition (Section 6, p. 113), and the statement, which the paper gives as Lemma 9 without proof (Section 6, p. 113). The undecidability is derived here from the halting statement for two-counter machines started with zero counters on [the universality page](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md).
