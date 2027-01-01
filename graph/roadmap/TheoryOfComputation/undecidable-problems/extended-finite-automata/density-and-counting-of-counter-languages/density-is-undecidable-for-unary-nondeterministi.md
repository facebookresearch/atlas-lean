# Density is undecidable for unary nondeterministic two-pushdown automata with one reversal each

No algorithm decides whether a given unary language, accepted by a real-time nondeterministic automaton with two pushdowns each of
which reverses at most once, is dense.

Over a one-letter alphabet $\{a\}$, a language $L$ is
[dense](prefix-suffix-and-infix-dense-languages.md) exactly when $\mathrm{inf}(L) = a^*$, that is, when $L$ is infinite.

**Theorem.** It is undecidable, given a unary language $L$ accepted by a one-way nondeterministic real-time automaton with two
pushdowns, both $1$-reversal-bounded, whether $L$ is dense.

The source conjectures that density is decidable for unary languages of one-way deterministic two-pushdown automata, so
nondeterminism is used here.

## Depends on

- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)
- [Pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/pushdown-automata/pda.md)
- [Pushdown Acceptor](pushdown-acceptor.md)
- [Stack Op](stack-op.md)
- [Reversal Count](reversal-count.md)
- [Is Reversal Bounded](is-reversal-bounded.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Density is undecidable for deterministic two-pushdown automata with one reversal each](density-is-undecidable-for-deterministic-two-pus.md)
- [Empty-input halting in the recurrent network reductions](../../../../ComputerScience/machine-learning/transformers-and-language-models/recurrent-language-models/empty-input-halting-in-rnn-reductions.md)

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23:189–199, 2018, doi:10.25596/jalc-2018-189; Section 3 of the version arXiv:1903.03018v1: Proposition 11 with its proof, and the conjecture before it.
