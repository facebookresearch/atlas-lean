# Nonemptiness of the intersection of two deterministic one-counter languages is undecidable

There is no algorithm that decides, given two [real-time deterministic one-counter automata](real-time-deterministic-one-counter-automaton.md) $M_1$ and $M_2$ over the same input alphabet, whether $L(M_1)\cap L(M_2)\ne\emptyset$.

## Depends on

- [Real-time deterministic one-counter automaton](real-time-deterministic-one-counter-automaton.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): halting from zero counters is undecidable
- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md): the instruction format

## Expansion

Find a refereed source with a locator for this classical fact; the cited paper uses it in the proof of its Theorem 5. The proof is a direct coding of the runs of a two-counter machine.

## Sources

- H. Fernau, P. Wolf and T. Yamakami, "Synchronizing deterministic push-down automata can be really hard", *Information and Computation* 295, 2023, article 105089, doi:[10.1016/j.ic.2023.105089](https://doi.org/10.1016/j.ic.2023.105089); in the numbering of arXiv:2005.01381v3, the proof of Theorem 5 (not read; unverified), which uses this fact.
- The proof given with this page is derived here.
