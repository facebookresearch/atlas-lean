# Counting-regularity is undecidable for real-time 2-ambiguous one-reversal pushdown automata

No algorithm decides whether a real-time, $2$-ambiguous, one-reversal-bounded pushdown automaton accepts a counting-regular language.

Use [finite final-state pushdown acceptors with moving accepting states](moving-accepting-state-pushdown-automata.md): the input alphabet $\Sigma$, state set and stack alphabet are finite, and a designated subset of states is accepting. Accepting states may still have outgoing moves. A computation accepts a word exactly when it reads the whole word and ends in an accepting state. Real-time means that every move reads one input letter; $2$-ambiguous means that every word has at most two accepting computations; and $1$-reversal-bounded means that every computation, accepting or not, changes at most once between non-decreasing and non-increasing stack height.

**Theorem.** It is undecidable, given such an automaton $M$, whether $L(M)$ is [counting-regular](../../counting-regular-languages/is-counting-regular.md).

## Depends on

- [Final-state pushdown acceptors with moving accepting states](moving-accepting-state-pushdown-automata.md)
- [Is Counting Regular](../../counting-regular-languages/is-counting-regular.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Halting histories yield two one-reversal DPDA languages](halting-history-one-reversal-dpda-pair.md)
- [Counting-regularity of intersections of one-reversal DPDA languages is undecidable](intersection-counting-regularity-of-dpda.md)
- [Every-third central-binomial generating series is not rational](central-binomial-every-third-series-not-rational.md)
- [Length generating functions of accepted words](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/rational-and-meromorphic-asymptotics/walks-and-transfer-matrices/accepted-word-length-resolvent.md)

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: Theorem 28 and its proof in Section 6, p. 17.
