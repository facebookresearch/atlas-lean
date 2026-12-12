# Counting-regularity of intersections of one-reversal DPDA languages is undecidable

No algorithm decides whether the intersection of the languages of two real-time, one-reversal-bounded deterministic pushdown automata is counting-regular, even when both languages are strongly counting-regular.

**Theorem.** It is undecidable, given two real-time $1$-reversal-bounded deterministic [pushdown automata](../../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md) $M_1$ and $M_2$ whose languages are [strongly counting-regular](../../counting-regular-languages/is-strongly-counting-regular.md), whether $L(M_1) \cap L(M_2)$ is [counting-regular](../../counting-regular-languages/is-counting-regular.md).

## Depends on

- [Pushdown automaton](../../../context-free-languages/grammars-and-pushdown-automata/pushdown-automata/pda.md)
- [Counting-regular languages](../../counting-regular-languages/is-counting-regular.md)
- [Strongly counting-regular languages](../../counting-regular-languages/is-strongly-counting-regular.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Every-third central-binomial generating series is not rational](central-binomial-every-third-series-not-rational.md)
- [Unambiguous reversal-bounded machines accept strongly counting-regular languages](unambiguous-reversal-bounded-strongly-co.md)

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: Theorem 27 and its proof in Section 6.
