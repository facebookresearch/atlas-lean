# Compact forbidden families

A finite family $\mathcal F$ of finite simple graphs is **compact** if there exist a member $F\in\mathcal F$, a real constant $C>0$, and a threshold $N\in\mathbb N$ such that for every $n\ge N$,

$$
\operatorname{ex}(n,F)\le C\,\operatorname{ex}(n,\mathcal F).
$$

The same member and constant must work for every $n$ beyond the threshold. The number on the left forbids only $F$; the number on the right forbids every member of the family. Cyclicity is not part of the definition of compactness.

## Depends on

- [Extremal number for one forbidden graph](../extremal-number-for-one-forbidden-graph.md)
- [The family extremal number on labelled hosts](labelled-family-extremal-number.md)

## Sources

- [Ten Proofs, compactness specification: `IsCompactFamily`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/J_CompactnessConjecture.lean#L27-L35)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
