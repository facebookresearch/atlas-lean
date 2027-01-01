# Nondeterministic membership and deterministic emptiness for checking stacks with two counters

For one-way checking stack automata with two reversal-bounded counters, Ibarra and McQuillan's equivalence of
decidability problems (Proposition 2) gives the following statement. The reversal bound is part of each machine
description.

- **Membership:** given a nondeterministic machine and a word, does the machine accept that word?
- **Emptiness:** given a deterministic machine, is its accepted language empty?

The first problem is decidable if and only if the second is decidable.

## Depends on

- [Checking stack operations and reversal bounds](checking-stack-automata-with-reversal-bounded.md)
- [Finite machine descriptions](machine.md), including the bound common to the two counters
- [One-way input](one-way.md)
- [Determinism on the observable guard](deterministic.md)
- [The nondeterministic class](ncsacm.md)
- [The deterministic class](dcsacm.md)
- [Acceptance by a finite computation](accepts.md)
- [The accepted language](language-3.md)
- [Membership of a word in a machine language](membership-problem.md)
- [Emptiness of a machine language](emptiness-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The marked input word](marked-word.md) and [head movement](move.md): the position on a fixed word fits in finite control.
- [Transition rules](rule.md): a certificate letter selects one rule of the simulated machine, even on a step that leaves its input head in place.
- [The initial configuration](initial-2.md): on the empty word the head starts at the right marker.
- [Legal steps](step-4.md): in the reverse simulation the control retains the guessed symbol on a stay and guesses the next symbol only on a right move.
- [Checking-stack steps](step-2.md) and [counter steps](step-3.md): both simulations copy the store instructions with the original reversal bound.
- [Mapping reductions computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Preservation of decidability under mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Closure of decidability under complement](../../../computability/decidable-and-recognizable-predicates/not.md): the reductions use nonemptiness.

## Sources

- O. H. Ibarra, I. McQuillan, "Variations of checking stack automata: obtaining unexpected decidability properties", *Theoretical Computer Science* 738:1–12, 2018, doi:[10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). Numbering of the version read, arXiv:1705.09732v2: Section 2 (store types, checking stacks, machines and the classes DCSACM(k) and NCSACM(k)) and Lemma 1 and Proposition 2 of Section 3.
