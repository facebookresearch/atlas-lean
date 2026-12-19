# The zero-branch normal-form step for two-counter machines

A deterministic two-counter machine starts with both counters zero. A test on counter $j$ has two transitions: a zero transition to one state, and a decrement transition to another (the target states need not be distinct). The normal form used in the stochastic game simulation requires that **the target of each zero transition** have at most one outgoing transition. It puts no such requirement on a decrement target merely because it is a decrement target.

The preprocessing step to account for is the passage from an arbitrary input machine to this restricted form. An expansion should specify the effective transformation and check that the original computation from zero is infinite exactly when the transformed computation from zero is infinite.

## Depends on

- [Two-register Minsky programs and their steps](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)

## Proof depends on

None.

## Sources

- M. Ummels and D. Wojtczak, [“The complexity of Nash equilibria in stochastic multiplayer games”](https://arxiv.org/pdf/1109.4017v2#page=27), *Logical Methods in Computer Science* 7(3:20), 2011, §4.3, opening of the proof of Theorem 4.9 on p. 27: the assumption on the target of a zero transition.
