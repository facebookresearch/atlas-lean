# Emptiness of a reset VASS language is decidable

Given a reset VASS over a finite alphabet, it is decidable whether its language is empty. Acceptance
means reaching a final state from the initial state with all counters initially zero; there is no
restriction on their values at the final state.

## Proof idea

The authors use coverability, not reachability of a prescribed final counter vector. Reset VASS are
well-structured transition systems, and nonemptiness asks whether a configuration in a final state
covers the zero vector there.

## Depends on

- [Languages of reset vector addition systems with states](reset-vass-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability of coverability for well-structured transition systems](../../../../Logic/temporal-logic/timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md)

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, Lemma 4.2 and the paragraph following it, p. 51:6.
