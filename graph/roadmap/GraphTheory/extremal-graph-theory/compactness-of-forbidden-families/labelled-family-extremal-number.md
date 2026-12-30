# The family extremal number on labelled hosts

For a finite forbidden family $\mathcal F$ and $n\in\mathbb N$, let $\mathcal A_n(\mathcal F)$ be the finite set of all $\mathcal F$-free simple graphs on the fixed vertex set $[n]=\{0,\ldots,n-1\}$. The **family extremal number** is

$$
\operatorname{ex}(n,\mathcal F)=\sup_{G\in\mathcal A_n(\mathcal F)} |E(G)|.
$$

The supremum is taken in $\mathbb N$. It is the largest admissible edge count when a host exists, and is $0$ when no host exists. It is the set of admissible hosts, not the forbidden family, whose emptiness gives this zero convention.

## Depends on

- [Freeness for a finite forbidden family](forbidden-family-freeness.md)
- [Edge Count](edge-count.md)

## Sources

- [Ten Proofs, compactness specification: `familyExtremal`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/J_CompactnessConjecture.lean#L14-L22)
- [Ten Proofs, the empty and nonempty cases of a finite natural supremum](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L9209-L9219)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
