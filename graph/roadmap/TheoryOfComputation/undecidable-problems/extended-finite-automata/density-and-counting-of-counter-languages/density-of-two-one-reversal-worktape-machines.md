# Density is undecidable for machines with two one-reversal worktapes

Two worktapes that each change direction once are enough to make density undecidable.

**Theorem.** It is undecidable, given a deterministic real-time Turing machine with a one-way read-only input and two $1$-reversal-bounded read/write worktapes, whether its language is dense. Here the machine is *real-time* if it has no $\lambda$-transitions, so that every move reads one input symbol; a worktape is *$1$-reversal-bounded* if its head changes at most once between moving left and moving right on every accepting computation; and the language is the set of input words on which the machine, having read the whole input, ends in a final state.

## Proof sketch

A store that is $1$-reversal-bounded is simulated by a worktape: while the head moves right it writes the symbols pushed, and while it moves back left it reads them in the reverse order, so one switch from pushing to popping is one change of direction of the head. A store that is $1$-reversal-bounded on every computation thus gives a worktape whose head changes direction at most once on every computation, and hence on every accepting one. A machine with two such worktapes therefore simulates a one-way real-time deterministic two-pushdown automaton with both stores $1$-reversal-bounded, in the sense of [real-time deterministic two-pushdown automata with one reversal each](real-time-deterministic-two-pushdown-automata.md), and the undecidability of [density is undecidable for real-time deterministic two-pushdown automata with one reversal each](density-of-real-time-two-pushdown-automata.md) carries over.

## Remarks

The source's claims beyond the statement above. Of the boundary between one and two worktapes it writes: "It is decidable, given L accepted by a NTM with a one-way read-only input and a k-reversal-bounded read/write worktape, whether L is dense." (arXiv:1903.03018v1, Proposition 2, page 4.) After Corollary 10 it writes: "This shows that decidability changes between one and two reversal-bounded worktapes for these kinds of Turing machines." (arXiv:1903.03018v1, page 8.)

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)

## Proof depends on

- [Real-time deterministic two-pushdown automata with one reversal each](real-time-deterministic-two-pushdown-automata.md)
- [Density is undecidable for real-time deterministic two-pushdown automata with one reversal each](density-of-real-time-two-pushdown-automata.md)

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23:189–199, 2018, doi:[10.25596/jalc-2018-189](https://doi.org/10.25596/jalc-2018-189); numbering of the version arXiv:1903.03018v1: Corollary 10 and the sentence before it (page 8), with Proposition 2 (page 4) and the sentence after Corollary 10 (page 8) for the contrast, and the definitions of the Turing machine and of a reversal-bounded worktape on page 3.
