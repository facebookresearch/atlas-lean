# Excluding a pair-layer copy from the retained host

Let $H$ be the pair-layer graph of initial order $m\ge4$ and depth $d$, with $dW/2>1$. Fix a dimension $j>0$ and a set $S$ of retained vertices. For each layer $i<d$ let $k$ be its size, and suppose

$$
\frac{1+\log_2 3}{k}+\frac12 h(1/k)<s.
$$

Impose the following exclusion on **each side** for each such $k$. Choose any tuple of $k$ parent words in $Q_j$ and assign a distinct child word to every unordered pair of parent indices. At each coordinate, group the pairs by the two parent bits: both zero, both one, or mixed. In each nonempty group take the binary entropy of the fraction of child bits equal to one; weight it by the fraction of all pairs in that group. Let $C$ be the average over coordinates of the sum of these weighted entropies. Whenever $C\le\beta-s$, the child words must not all be retained on the chosen side. The parent words in this test need not be retained.

Under these hypotheses $G_{j,r_j}(S)$ contains no subgraph isomorphic to $H$.

## Depends on

- [The entropy window for Hamming sampling](entropy-window.md)
- [The retained bipartite Hamming host](retained-host.md)
- [Pair-layer graphs](../pair-layer-graphs.md)

## Sources

- Claimed by OpenAI (unrefereed): OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), version updated August 6, 2026, Chapter 10 ("Compactness and degeneracy conjectures for extremal numbers") (not read; unverified).
- Claimed statement: as adapted in this repository, [Pair-layer exclusion at the sampling radius](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L8369-L8391).
- [Empirical error](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11562-L11564)
- [Parent bit classes](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L12803-L12821)
- [Coordinate weighting and averaging](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L13148-L13166)
- [Low-entropy child arrays](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L14529-L14536)
- [Retention of injective child arrays](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15406-L15441)
- [Union over all parent tuples](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15523-L15528)
- [Entropy increments and their telescoping contradiction](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11806-L11842)
- [Copy potentials and the exclusion argument](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17446-L17530)
- [Exclusion at the sampling radius](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17915-L17937)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
