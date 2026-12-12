# The two-variable reduction from counter-machine halting

The reduction in Bérard, Bollig, Lehaut and Sznajder’s Theorem 5 starts from a deterministic machine with two initially zero counters, increment, decrement and zero tests, and a designated halting state. Its target is asynchronous synthesis for a sentence using two reusable variables, same-process equivalence, position order and immediate successor, with no private processes on either side.

The construction adapts Figueira and Praveen’s encoding for games of repeating values. Environment chooses transitions; System responds or challenges a zero test. In the intended simulation the two counter values count identities used so far only by System and only by Environment, respectively. These are histories of *shared* processes, not private process types.

The proof task is to specify an effective translation and verify both directions: a halting run should give a strategy winning on some finite shared population, and a winning strategy on any allowed population should imply that the machine halts. Compatibility and fairness apply to finite plays as well as infinite ones.

## Depends on

- [Parameterized synthesis and winning populations](winning-populations-and-synthesis.md)
- [First-order logic on process executions](first-order-execution-logic.md)
- [Halting instances in the two-counter reductions](two-counter-halting-instances.md)

## Proof depends on

- [Undecidability of two-counter halting](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Games of repeating values with past obligations](../../infinite-state-games/games-of-repeating-values/games-of-repeating-values-with-past-obligations.md) (the counter encoding adapted in the proof)

## Sources

- B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, [Parameterized Synthesis for Fragments of First-Order Logic over Data Words](https://doi.org/10.1007/978-3-030-45231-5_6), FoSSaCS 2020, §3, proof sketch of Theorem 5; [full version](https://arxiv.org/abs/1910.14294v1), Appendix A.
- D. Figueira and M. Praveen, [Playing with repetitions in data words using energy games](https://doi.org/10.1145/3209108.3209154), LICS 2018, the two-counter reduction for games with past obligations.
