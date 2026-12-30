# Quantitative form of the claimed counterexample to extremal compactness

It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science* (chapter 10; the source is a preprint) that there exist a nonempty finite family $\mathcal F$ of connected bipartite simple graphs each containing a cycle, and reals $c,C>0$, satisfying all of the following:

- For every $F\in\mathcal F$ and all sufficiently large $n$, $\operatorname{ex}(n,F)\ge c n^{4/3}$; $c$ is common to all members.
- For every natural $n$ and every $\mathcal F$-free simple graph $H$ on $n$ vertices, $|E(H)|^{16}\le C n^{21}$, with the powers taken in the reals.
- For every natural $n$, $\operatorname{ex}(n,\mathcal F)^{16}\le C n^{21}$ with the same $C$. Here $21/16=4/3-1/48$ and $1/48>0$.
- The exhibited family would not be compact, which would give a negative answer to Erdős Problem 180.

## Depends on

- [Freeness for a finite forbidden family](forbidden-family-freeness.md)
- [Extremal number for one forbidden graph](../extremal-number-for-one-forbidden-graph.md)
- [The family extremal number on labelled hosts](labelled-family-extremal-number.md)
- [Cyclic forbidden families](cyclic-forbidden-families.md)
- [Compact forbidden families](compact-forbidden-families.md)

## Proof depends on

- [Attainment of the family extremal number](attainment-of-the-family-extremal-number.md)

## Expansion

Specify the finite forbidden family and check connectedness, bipartiteness and cycles of each member. Prove the common singleton lower estimate and the host bound, pass the latter to the finite maximum with the same constant, and compare the distinct powers to rule out a compactness witness.

## Sources

- [OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 10](https://cdn.openai.com/pdf/ten-proofs-oai.pdf)
- [Pinned statement: `quantitativeCompactnessCounterexample`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/J_CompactnessConjecture.lean#L52-L69)
- [OpenAI's formal development: family bound from the host bound](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L9209-L9236)
- [OpenAI's formal development: `quantitativeCompactnessCounterexample`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L9320-L9346)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
