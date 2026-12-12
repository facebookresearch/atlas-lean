# Density is undecidable for unary nondeterministic two-pushdown automata with one reversal each

No algorithm decides whether a given unary language, accepted by a real-time nondeterministic automaton with two pushdowns each of which reverses at most once, is dense.

A language $L \subseteq \Sigma^*$ is *dense*, or infix-dense, if every word of $\Sigma^*$ is an infix of some word of $L$, in the sense of [prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md). Over a one-letter alphabet $\{a\}$ this says $\mathrm{inf}(L) = a^*$, that is, that $L$ is infinite.

**Proposition.** It is undecidable, given a unary language $L$ accepted by a one-way nondeterministic real-time automaton with two $1$-reversal-bounded pushdowns, whether $L$ is dense.

The source conjectures that density is decidable for unary languages of one-way deterministic two-pushdown machines, so the nondeterminism matters here.

## Depends on

- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)
- [Real-time deterministic two-pushdown automata with one reversal each](real-time-deterministic-two-pushdown-automata.md)
- [Pushdown automaton](../../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A unary nondeterministic two-pushdown automaton that counts the moves of a deterministic one](unary-simulation-of-a-two-pushdown-automaton.md)
- [Emptiness is undecidable for real-time deterministic two-pushdown automata](emptiness-of-real-time-two-pushdown-automata.md)

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23:189–199, 2018, doi:[10.25596/jalc-2018-189](https://doi.org/10.25596/jalc-2018-189); read in arXiv:1903.03018v1 ([arXiv](https://arxiv.org/abs/1903.03018v1)), whose numbering is used and whose published numbering and text were not checked: Proposition 11 with its proof, and the conjecture stated before it.
