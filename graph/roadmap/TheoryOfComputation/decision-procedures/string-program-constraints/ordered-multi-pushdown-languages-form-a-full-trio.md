# Ordered multi-pushdown languages form a full trio

The class of ordered multi-pushdown languages contains nonempty languages and has the following effective closures. Let $L$ be over an alphabet $A$. For every finite alphabet $B$, including one with letters outside $A$, the class effectively contains:

1. the $B$-projection of $L$, obtained by deleting every letter outside $B$ and viewed as a language over $A \cap B$;
2. the $B$-upward closure of $L$, obtained by inserting arbitrary letters of $B$ and viewed as a language over $A \cup B$; and
3. the intersection of $L$ with a regular language.

For OMPAs, projection replaces transitions on symbols outside $B$ by $\varepsilon$-transitions. Upward closure first enlarges the input alphabet to $A \cup B$ when $B$ has fresh letters, then adds input-only loops for the letters of $B$. Neither construction changes the ordered discipline on stack pops. Thus ordered multi-pushdown languages form a full trio in the source's sense.

## Depends on

- [Ordered multi-pushdown automata and languages](ordered-multi-pushdown-automata-and-languages.md)

## Proof depends on

None.

## Sources

- P. A. Abdulla, M. F. Atig, V. Dave and S. N. Krishna, "On the separability problem of string constraints", 31st International Conference on Concurrency Theory (CONCUR 2020), LIPIcs 171, Article 16, 2020, doi:[10.4230/LIPIcs.CONCUR.2020.16](https://doi.org/10.4230/LIPIcs.CONCUR.2020.16): Section 4, Lemma 3; full version arXiv:2005.09489v2, <https://arxiv.org/abs/2005.09489v2>, Appendix C.1 (the three effective closure constructions).
