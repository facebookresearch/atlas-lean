# Counting-regularity of complements of real-time 2-ambiguous one-reversal pushdown languages is undecidable

No algorithm decides whether the complement of the language of a real-time, $2$-ambiguous, one-reversal-bounded pushdown automaton is counting-regular.

**Theorem.** It is undecidable, given a finite [pushdown automaton](../../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md) $M$ with finitely many states and stack symbols that is real-time (it reads one input symbol at every move), $2$-ambiguous (every word has at most two accepting computations), and $1$-reversal-bounded (in every computation the stack height changes at most once from non-decreasing to non-increasing), whether $\overline{L(M)}$ is [counting-regular](../../counting-regular-languages/is-counting-regular.md).

For the machine in the reduction, the complement is the intersection of the two deterministic languages. It is empty when the simulated Turing machine does not halt; when the machine halts, its generating function is not rational and hence it is not counting-regular.

## Depends on

- [Pushdown automaton](../../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md)
- [Counting-regular languages](../../counting-regular-languages/is-counting-regular.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Counting-regularity of intersections of one-reversal DPDA languages is undecidable](intersection-counting-regularity-of-dpda.md)

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: Theorem 28 and its proof in Section 6.
