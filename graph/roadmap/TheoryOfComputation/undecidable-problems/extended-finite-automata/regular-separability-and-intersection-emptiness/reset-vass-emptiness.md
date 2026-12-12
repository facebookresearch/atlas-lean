# Emptiness of a reset VASS language is decidable

Given a reset VASS over a finite alphabet, it is decidable whether its language is empty. Acceptance
means reaching a final state from the initial state with all counters initially zero; there is no
restriction on their values at the final state.

## Proof idea

The authors use coverability, not reachability of a prescribed final counter vector. The target
specifies a final control state and a lower bound of zero in each counter, with no upper bound on
the counter values. In the reset-net coverability procedure, the componentwise marking order
is decidable and finite predecessor bases can be computed. These are the effectiveness conditions
of the backward test for well-structured systems.

## Depends on

- [Languages of reset vector addition systems with states](reset-vass-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Coverability for Petri nets with reset arcs](reset-net-coverability.md)
- [Decidability of coverability for well-structured transition systems](../../../../Logic/temporal-logic/timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md)

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, Lemma 4.2 and the paragraph following it, p. 51:6.
- M. Leuschel and H. Lehmann, [“Coverability of Reset Petri Nets and Other Well-Structured Transition Systems by Partial Deduction”](https://stups.hhu-hosting.de/downloads/pdf/LeLe00_53.pdf), Computational Logic 2000, §2, “Coverability Analysis” (effective predecessor bases for reset nets).
