# Emptiness is undecidable for letter-bounded two-way deterministic two-counter machines

No algorithm decides emptiness for two-way deterministic finite automata with two reversal-bounded counters, even among machines whose accepted languages are letter-bounded.

**Theorem.** Let $2\mathrm{DCM}(2)$ denote the [two-way deterministic finite automata with two reversal-bounded counters](two-dcm.md). There is no algorithm that, on every $2\mathrm{DCM}(2)$ machine $M$ whose language $L(M)$ is [letter-bounded](../is-letter-bounded.md), correctly decides whether $L(M) = \emptyset$.

## Depends on

- [Two DCM](two-dcm.md)
- [Is Letter Bounded](../is-letter-bounded.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra, I. McQuillan, "Variations of checking stack automata: obtaining unexpected decidability properties", *Theoretical Computer Science* 738:1–12, 2018, doi:[10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). Numbering of the version read, arXiv:1705.09732v2: Proposition 8, which states the result and credits O. H. Ibarra, "Reversal-bounded multicounter machines and their decision problems", *Journal of the ACM* 25(1):116–133, 1978.
