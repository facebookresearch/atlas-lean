# Counting-regularity is undecidable for real-time 2-ambiguous one-reversal pushdown automata

No algorithm decides whether a real-time, $2$-ambiguous, one-reversal-bounded pushdown automaton accepts a counting-regular language.

**Theorem.** It is undecidable, given a finite [pushdown automaton](../../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md) $M$ with finitely many states and stack symbols that is real-time (it reads one input symbol at every move), $2$-ambiguous (every word has at most two accepting computations), and $1$-reversal-bounded (in every computation the stack height changes at most once from non-decreasing to non-increasing), whether $L(M)$ is [counting-regular](../../counting-regular-languages/is-counting-regular.md).

The reduction complements the two deterministic languages from the intersection problem and accepts their union by choosing between the two deterministic machines. Thus each word has at most two accepting computations and the stack reverses at most once. On the constructed instances, if the simulated Turing machine does not halt, the intersection is empty and $L(M)$ is the set of all words. If it halts, the intersection has non-rational generating function $f(z)$, while $L(M)$ has generating function $1/(1 - sz) - f(z)$ for the alphabet size $s$, so $L(M)$ cannot be counting-regular.

## Depends on

- [Pushdown automaton](../../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md)
- [Counting-regular languages](../../counting-regular-languages/is-counting-regular.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Counting-regularity of intersections of one-reversal DPDA languages is undecidable](intersection-counting-regularity-of-dpda.md)
- [Every-third central-binomial generating series is not rational](central-binomial-every-third-series-not-rational.md)
- [Length generating functions of accepted words](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/rational-and-meromorphic-asymptotics/walks-and-transfer-matrices/accepted-word-length-resolvent.md)

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: Theorem 28 and its proof in Section 6.
