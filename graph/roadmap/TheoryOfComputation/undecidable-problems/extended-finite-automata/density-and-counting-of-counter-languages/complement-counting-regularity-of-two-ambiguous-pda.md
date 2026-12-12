# Counting-regularity of complements of real-time 2-ambiguous one-reversal pushdown languages is undecidable

No algorithm decides whether the complement of the language of a real-time, $2$-ambiguous, one-reversal-bounded pushdown automaton is counting-regular.

Use [finite final-state pushdown acceptors with moving accepting states](moving-accepting-state-pushdown-automata.md): the input alphabet $\Sigma$, state set and stack alphabet are finite, and a designated subset of states is accepting. Accepting states may still have outgoing moves. A computation accepts a word exactly when it reads the whole word and ends in an accepting state. Real-time means that every move reads one input letter; $2$-ambiguous means that every word has at most two accepting computations; and $1$-reversal-bounded means that every computation, accepting or not, changes at most once between non-decreasing and non-increasing stack height. Write $\overline{L(M)} = \Sigma^* \setminus L(M)$.

**Theorem.** It is undecidable, given such an automaton $M$, whether $\overline{L(M)}$ is [counting-regular](../../counting-regular-languages/is-counting-regular.md).

## Depends on

- [Final-state pushdown acceptors with moving accepting states](moving-accepting-state-pushdown-automata.md)
- [Is Counting Regular](../../counting-regular-languages/is-counting-regular.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Counting-regularity of intersections of one-reversal DPDA languages is undecidable](intersection-counting-regularity-of-dpda.md)

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: Theorem 28 and its proof in Section 6, p. 17.
