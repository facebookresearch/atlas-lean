# Nondeterministic membership and deterministic emptiness for checking stacks with two counters

For one-way checking stack automata with two reversal-bounded counters, Ibarra and McQuillan's equivalence of
decidability problems (Proposition 2) gives the following statement. The reversal bound is part of each machine
description.

- **Membership:** given a nondeterministic machine and a word, does the machine accept that word?
- **Emptiness:** given a deterministic machine, is its accepted language empty?

The first problem is decidable if and only if the second is decidable.

## Depends on

- [Checking stack operations and reversal bounds](checking-stack-automata-with-reversal-bounded.md)
- [The nondeterministic class](ncsacm.md)
- [The deterministic class](dcsacm.md)
- [Membership of a word in a machine language](membership-problem.md)
- [Emptiness of a machine language](emptiness-problem.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Preservation of decidability under mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The missing results are the two effective reductions between nondeterministic membership and deterministic
nonemptiness for these machines.

## Sources

- O. H. Ibarra, I. McQuillan, "Variations of checking stack automata: obtaining unexpected decidability properties", *Theoretical Computer Science* 738:1–12, 2018, doi:[10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). Numbering of the version read, arXiv:1705.09732v2: Section 2 (store types, checking stacks, machines and the classes DCSACM(k) and NCSACM(k)) and Lemma 1 and Proposition 2 of Section 3.
