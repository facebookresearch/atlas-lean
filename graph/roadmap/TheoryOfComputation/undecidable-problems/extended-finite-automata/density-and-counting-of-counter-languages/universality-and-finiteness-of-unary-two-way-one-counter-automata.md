# Universality and finiteness are undecidable for unary two-way automata with one counter

Let $2\mathrm{DFA}$ be the two-way deterministic finite automata, a two-way automaton as in [the deterministic two-way automaton](../../../automata-and-formal-languages/regular-languages-and-finite-automata/two-way-finite-automata/two-way-dfa.md), with end-markers on both sides of the input added; it accepts when it enters an accepting state; a *two-way deterministic automaton with one unrestricted counter* adds one counter over the natural numbers that each transition increments, decrements or leaves alone and whose zero test the transition may read, with no bound on the number of reversals, as in [reversal-bounded counter machines](reversal-bounded-counter-machines.md) but with a two-way input head and no reversal bound. A language $L \subseteq \Sigma^*$ is *dense* if every word of $\Sigma^*$ is an infix of some word of $L$, as in [prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md).

**Theorem (Ibarra and McQuillan).** It is undecidable, given a two-way deterministic finite
automaton $M$ with one unrestricted counter over a one-letter input alphabet $\{a\}$, whether
$L(M) = a^*$; and it is undecidable, for the same machines, whether $L(M)$ is finite
(Corollary 15).

The two questions are undecidable for the same reason as
[density](density-of-unary-two-way-one-counter-automata.md): the construction behind that result sends a two-counter machine $Z$ to a
machine $M$ whose language is $a^*$ when $Z$ does not halt and finite when it does. So $L(M)$
is dense, equals $a^*$ and is infinite exactly when $Z$ does not halt, and finite exactly when
it halts.

## Depends on

- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)
- [Deterministic two-way automaton](../../../automata-and-formal-languages/regular-languages-and-finite-automata/two-way-finite-automata/two-way-dfa.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Density is undecidable for unary two-way automata with one counter](density-of-unary-two-way-one-counter-automata.md)
- [Two-counter machines are universal](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable for two-counter machines whose counters are unbounded when they do not halt](halting-of-two-counter-machines-with-unbounded-counters.md)

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23 (2018), pp. 189–199, doi:10.25596/jalc-2018-189; read as arXiv:1903.03018v1, <https://arxiv.org/abs/1903.03018v1>, whose numbering is used here: Corollary 15, with the construction in the proof of Proposition 14 that it uses.
