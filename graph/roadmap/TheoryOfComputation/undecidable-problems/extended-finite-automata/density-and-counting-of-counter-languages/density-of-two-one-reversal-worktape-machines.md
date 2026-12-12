# Density is undecidable for machines with two one-reversal worktapes

Two worktapes that each change direction once are enough to make density undecidable, while one reversal-bounded worktape leaves it decidable.

**Theorem.** It is undecidable, given a deterministic real-time Turing machine with a one-way read-only input and two $1$-reversal-bounded worktapes, whether its language is dense.

## Proof sketch

A $1$-reversal-bounded worktape simulates a $1$-reversal-bounded pushdown store: while its head moves right it writes the symbols pushed, and while it moves back left it reads them in the reverse order, so one change of direction matches one switch from pushing to popping. A machine of this kind therefore simulates a one-way real-time deterministic two-pushdown automaton with both stores $1$-reversal-bounded, in the sense of [real-time deterministic two-pushdown automata with one reversal each](real-time-deterministic-two-pushdown-automata.md), and the undecidability of [density is undecidable for real-time deterministic two-pushdown automata](density-of-real-time-two-pushdown-automata.md) carries over.

## Remarks

The boundary lies between one and two worktapes: for a nondeterministic Turing machine with a one-way read-only input and a single $k$-reversal-bounded worktape it is decidable whether the language is dense, because the store language of such a machine is regular (Proposition 2 of the source, from its Proposition 1).

## Depends on

- [Real-time deterministic two-pushdown automata with one reversal each](real-time-deterministic-two-pushdown-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)

## Proof depends on

- [Density is undecidable for real-time deterministic two-pushdown automata](density-of-real-time-two-pushdown-automata.md)

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23:189–199, 2018, doi:[10.25596/jalc-2018-189](https://doi.org/10.25596/jalc-2018-189); numbering of the version arXiv:1903.03018v1: Corollary 10 and the sentence before it, with Proposition 2 and the sentence after Corollary 10 for the contrast.
