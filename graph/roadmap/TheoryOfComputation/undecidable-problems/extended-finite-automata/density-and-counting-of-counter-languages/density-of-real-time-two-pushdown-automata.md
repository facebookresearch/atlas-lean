# Density is undecidable for real-time deterministic two-pushdown automata with one reversal each

No algorithm decides whether every word is an infix of a word accepted by a given real-time deterministic automaton with two pushdowns, each of which changes at most once between pushing and popping.

**Theorem.** It is undecidable, given a one-way real-time deterministic two-pushdown automaton with both stores $1$-reversal-bounded, in the sense of [real-time deterministic two-pushdown automata with one reversal each](real-time-deterministic-two-pushdown-automata.md), whether its language is dense, that is, whether every word over the input alphabet is an infix of an accepted word.

## Proof sketch

Emptiness is undecidable for this model, by [emptiness is undecidable for real-time deterministic two-pushdown automata with one reversal each](emptiness-of-real-time-two-pushdown-automata.md). The family of its languages is effectively closed under right marked concatenation with regular languages: given a machine $M$ for $L$ over $\Sigma$, a new symbol $\$$ and a deterministic finite automaton for $R$, a machine for $L\$R$ runs $M$ until the marker. On reading the marker it moves to a rejecting sink if the current state of $M$ is not final, and otherwise it runs the automaton for $R$ on the rest of the input, accepting exactly when that automaton ends in a final state; this happens in real time and without touching either store again, so both stores still reverse at most once. Density is therefore undecidable, by [undecidable emptiness gives undecidable density](undecidable-emptiness-gives-undecidable-density.md).

## Remarks

For nondeterministic machines density is undecidable already over a unary alphabet; that case is [density is undecidable for unary nondeterministic two-pushdown automata with one reversal each](density-is-undecidable-for-unary-nondeterministi.md).

The source's claims beyond the statement above. Of the unary case for deterministic machines it writes: "It is not clear whether (or not) the result above can be extended to unary languages accepted by one-way deterministic two pushdown machines. In fact, we conjecture that density is decidable for this model." (arXiv:1903.03018v1, page 8, after Corollary 10.)

## Depends on

- [Real-time deterministic two-pushdown automata with one reversal each](real-time-deterministic-two-pushdown-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)

## Proof depends on

- [Emptiness is undecidable for real-time deterministic two-pushdown automata with one reversal each](emptiness-of-real-time-two-pushdown-automata.md)
- [Undecidable emptiness gives undecidable density](undecidable-emptiness-gives-undecidable-density.md)
- [Right marked concatenation](right-marked-concatenation.md)

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23:189–199, 2018, doi:[10.25596/jalc-2018-189](https://doi.org/10.25596/jalc-2018-189); numbering of the version arXiv:1903.03018v1: Corollary 9 (page 8), with Proposition 7 (page 7) and Construction 8 (page 8).
