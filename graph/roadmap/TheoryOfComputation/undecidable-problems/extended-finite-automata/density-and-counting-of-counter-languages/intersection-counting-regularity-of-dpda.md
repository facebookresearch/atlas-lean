# Counting-regularity of intersections of one-reversal DPDA languages is undecidable

No algorithm decides whether the intersection of the languages of two real-time, one-reversal-bounded deterministic pushdown automata is counting-regular, even when both languages are strongly counting-regular.

Use [finite final-state pushdown acceptors with moving accepting states](moving-accepting-state-pushdown-automata.md): the input alphabet, state set and stack alphabet are finite, and a designated subset of states is accepting. Accepting states may still have outgoing moves. A computation accepts a word exactly when it reads the whole word and ends in an accepting state. Real-time means that every move reads one input letter; deterministic means that at most one move is available from each configuration; and $1$-reversal-bounded means that every computation, accepting or not, changes at most once between non-decreasing and non-increasing stack height.

**Theorem.** It is undecidable, given two such automata $M_1$ and $M_2$ whose languages are [strongly counting-regular](../../counting-regular-languages/is-strongly-counting-regular.md), whether $L(M_1) \cap L(M_2)$ is [counting-regular](../../counting-regular-languages/is-counting-regular.md).

## Depends on

- [Final-state pushdown acceptors with moving accepting states](moving-accepting-state-pushdown-automata.md)
- [Is Counting Regular](../../counting-regular-languages/is-counting-regular.md)
- [Is Strongly Counting Regular](../../counting-regular-languages/is-strongly-counting-regular.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Halting histories yield two one-reversal DPDA languages](halting-history-one-reversal-dpda-pair.md)
- [Every-third central-binomial generating series is not rational](central-binomial-every-third-series-not-rational.md)

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: Theorem 27 and its proof in Section 6, pp. 16–17.
