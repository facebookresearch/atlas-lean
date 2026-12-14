# Emptiness for deterministic checking stack automata with two counters is undecidable

No algorithm decides, given a one-way deterministic checking stack automaton with two reversal-bounded counters, whether it
accepts some word, although membership for such automata is decidable.

**Theorem.** The emptiness problem for $\mathrm{DCSACM}(2)$, in the sense of
[checking stack automata with reversal-bounded counters](checking-stack-automata-with-reversal-bounded.md), is undecidable.

Emptiness remains undecidable for the no-read/no-counter restriction of $\mathrm{DCSACM}(2)$ (the machine may enter the stack
and use the counters only after reaching the right input end-marker), even over letter-bounded languages. With one counter,
emptiness is decidable under the no-read/no-decrease restriction, while decidability of emptiness for unrestricted
$\mathrm{DCSACM}(1)$ is equivalent to an open problem (emptiness for two-way nondeterministic finite automata with one
reversal-bounded counter).

## Depends on

- [One-way checking stack machines and reversal bounds](checking-stack-automata-with-reversal-bounded.md)
- [The deterministic machine class](dcsacm.md)
- [Emptiness of the accepted language](emptiness-problem.md)
- [Letter-bounded languages](../is-letter-bounded.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Empty-word membership for nondeterministic checking stack automata with two counters is undecidable](empty-word-membership-for-nondeterministic-checking-stack-automata-with-two-counters.md)
- [Emptiness is undecidable for letter-bounded two-way deterministic two-counter machines](emptiness-for-two-way-deterministic-two-counter-machines-over-letter-bounded-languages.md)
- [Equivalence of nondeterministic membership and deterministic emptiness as decidability questions](store-machine-membership-and-emptiness.md)

## Expansion

Two results remain for the no-read/no-counter restriction:

- Emptiness is undecidable for deterministic two-way automata with two reversal-bounded counters, even for
  letter-bounded languages.
- Every such letter-bounded language is accepted by a one-way deterministic checking stack automaton with two
  reversal-bounded counters under the no-read/no-counter restriction, effectively given the two-way automaton.

## Sources

- O. H. Ibarra, I. McQuillan, "Variations of checking stack automata: obtaining unexpected decidability properties", *Theoretical Computer Science* 738:1–12, 2018, doi:[10.1016/j.tcs.2018.04.024](https://doi.org/10.1016/j.tcs.2018.04.024). Numbering of the version read, arXiv:1705.09732v2: Corollary 10 (emptiness), Proposition 2 (equivalent decidability properties), Corollary 17 (the no-read/no-counter restriction), Corollary 14 and Proposition 12 (one counter).
