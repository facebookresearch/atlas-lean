# Big-O form of the claimed counterexample to extremal compactness

It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* (chapter 10; the source is a preprint) that there are a nonempty finite family $\mathcal F$ of connected bipartite cyclic graphs and a real $c>0$ such that each member $F$ satisfies $\operatorname{ex}(n,F)\ge c n^{4/3}$ for sufficiently large $n$, but $\operatorname{ex}(n,\mathcal F)=O(n^{4/3-1/48})$. Such a family would not be compact, which would give a negative answer to Erdős Problem 180.

## Depends on

- [Extremal number for one forbidden graph](../extremal-number-for-one-forbidden-graph.md)
- [The family extremal number on labelled hosts](labelled-family-extremal-number.md)
- [Cyclic forbidden families](cyclic-forbidden-families.md)
- [Compact forbidden families](compact-forbidden-families.md)

## Proof depends on

- [Quantitative form of the claimed counterexample to extremal compactness](quantitative-compactness-counterexample.md)

## Sources

- [OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 10](https://cdn.openai.com/pdf/ten-proofs-oai.pdf)
- [Pinned statement: `compactnessCounterexample_bigO`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/J_CompactnessConjecture.lean#L72-L85)
- [OpenAI's formal development: `compactnessCounterexample_bigO`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L9348-L9371)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
