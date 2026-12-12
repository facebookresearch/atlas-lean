# Ordered multi-pushdown languages form a full trio

The class of ordered multi-pushdown languages is effectively closed under each of the following operations, for every finite alphabet $B$, and hence forms a full trio in the source's sense:

1. deleting every letter outside $B$ from every word (the $B$-projection);
2. for a subalphabet $B$, inserting arbitrary letters of $B$ anywhere in every word (the $B$-upward closure); and
3. intersection with a regular language.

The first two closures are obtained by replacing transitions outside $B$ by $\varepsilon$-transitions and by adding input-only $B$-loops, respectively; neither changes the ordered discipline on stack pops.

## Depends on

- [Ordered multi-pushdown automata and languages](ordered-multi-pushdown-automata-and-languages.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): Section 4, Lemma 3; full version arXiv:2005.09489v2, <https://arxiv.org/abs/2005.09489v2>, Appendix C.1 (the three effective closure constructions).
