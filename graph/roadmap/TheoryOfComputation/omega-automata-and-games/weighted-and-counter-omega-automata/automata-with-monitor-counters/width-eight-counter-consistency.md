# The width-eight counter-consistency obligation

The proof of Theorem 5.1 of Chatterjee, Henzinger and Otop starts from the [undecidability of deterministic two-counter halting](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) and uses a threshold of zero. Its [Boolean checks](boolean-consistency-of-computation-blocks.md) inspect the control state and distinguish zero from a positive counter. Condition (C2) concerns what they do not check: the two numerical updates between adjacent configurations.

## Expansion

For each deterministic two-counter machine $M$, the construction to be verified has a deterministic master and sum-valued slaves. The source divides its comparisons into two groups of four, for alternating pairs of adjacent configurations. Each group uses two signed returns per machine counter to compare its prescribed and encoded successor values. The task is to specify the invocations and their weights, verify that the larger of the two returns is zero for a correct update and at least one for an incorrect update, and verify that no accepting run ever has more than eight invocations active at once.

The reduction needs the following equivalence for each master function separately: $M$ has an accepting computation if and only if some infinite word has value at most zero. For the supremum, an erroneous positive return anywhere counts; for the limit supremum, finitely many such returns do not affect the limit. The proof therefore looks for a sequence of valid accepting computations in the first case and an eventually valid sequence in the second. The [translation to monitor counters](bounded-width-translation-to-monitor-counters.md) is the subsequent step, not the counter-consistency check itself.

## Depends on

- [Boolean consistency of encoded two-counter computations](boolean-consistency-of-computation-blocks.md)
- [Bounded width for nested weighted automata with sum-valued slaves](bounded-width-nested-sum-automata.md)

## Proof depends on

The numerical check requires verifying the two signed returns for each prescribed counter update and the width bound for their invocation schedule. Undecidability of two-counter halting is used afterward to infer undecidability of emptiness; it establishes neither the signed comparisons nor the width bound.

## Sources

- K. Chatterjee, T. A. Henzinger and J. Otop, [“Quantitative Automata under Probabilistic Semantics”](https://arxiv.org/pdf/1604.06764v4), *Logical Methods in Computer Science* 15(3):16 (2019), Theorem 5.1 and its proof, pp. 16:16–17, especially condition (C2) on p. 16:17.
