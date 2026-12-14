# Emptiness is undecidable for letter-bounded two-way deterministic two-counter machines

No algorithm decides emptiness for two-way deterministic finite automata with two reversal-bounded counters, even among machines whose accepted languages are letter-bounded.

**Theorem.** Let $2\mathrm{DCM}(2)$ denote the [two-way deterministic finite automata with two reversal-bounded counters](two-dcm.md). There is no algorithm that, on every $2\mathrm{DCM}(2)$ machine $M$ whose language $L(M)$ is [letter-bounded](../is-letter-bounded.md), correctly decides whether $L(M) = \emptyset$.

## Depends on

- [Two DCM](two-dcm.md)
- [Language](language-3.md)
- [Is Letter Bounded](../is-letter-bounded.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- O. H. Ibarra, [“Reversal-Bounded Multicounter Machines and Their Decision Problems”](https://doi.org/10.1145/322047.322058), *Journal of the ACM* 25(1):116–133, 1978, the original undecidability result credited by Ibarra–McQuillan Proposition 8 (exact theorem or section not read; unverified).
- O. H. Ibarra, I. McQuillan, “Variations of checking stack automata: obtaining unexpected decidability properties”, *Theoretical Computer Science* 738:1–12, 2018, doi:[10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). Numbering of the version read, arXiv:1705.09732v2: Proposition 8, which explicitly states the result for $2\mathrm{DCM}(2)$ over letter-bounded languages and credits Ibarra 1978.
