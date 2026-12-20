# Letter-bounded emptiness with a checking stack and two counters

Even among one-way deterministic checking stack automata with two reversal-bounded counters satisfying the no-read/no-counter restriction, no algorithm decides whether the accepted language is empty. This remains true when the machine is promised to accept a letter-bounded language: there are letters $a_1,\ldots,a_r$ such that every accepted word belongs to $a_1^*\cdots a_r^*$. It is the language, not the alphabet, that is restricted in this way.

Ibarra and McQuillan start from the undecidability of emptiness for two-way deterministic machines with two reversal-bounded counters over letter-bounded languages. Copying the input to the checking stack gives a no-read/no-counter machine with exactly the same language, so both the letter bound and the emptiness answer are preserved.

## Depends on

- [The no-read/no-counter restriction](no-read-no-counter.md)
- [The emptiness problem](emptiness-problem.md)
- [Letter-bounded languages](../is-letter-bounded.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Simulating two-way input on a checking stack](input-copy-simulation.md)
- [The lower-bound reduction for two-way counter machines](two-way-counter-source-reduction.md)

## Sources

- O. H. Ibarra and I. McQuillan, “Variations of checking stack automata: Obtaining unexpected decidability properties,” *Theoretical Computer Science* 738 (2018), 1–12, [doi:10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). [arXiv:1705.09732v2](https://arxiv.org/abs/1705.09732v2), Corollary 17, using Proposition 8 and the input-copy construction in the proof of Proposition 13 as noted before Corollary 15; Section 2 for letter-bounded languages.
