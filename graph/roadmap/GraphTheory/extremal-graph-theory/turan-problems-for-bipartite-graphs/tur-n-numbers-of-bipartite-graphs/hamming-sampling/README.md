# Hamming sampling for pair-layer graphs

Sampling the two sides of a Hamming host must preserve enough edges without admitting a copy of the forbidden graph. An entropy window determines the sampling rate. The exclusion and tail estimates then produce a dense sample for the same fixed pair-layer graph in every sufficiently large dimension.

- [The entropy window for Hamming sampling](entropy-window.md)
- [The retained bipartite Hamming host](retained-host.md)
- [Excluding a pair-layer copy from the retained host](layer-exclusion.md)
- [Vertex and edge tails under two-sided sampling](sampling-tails.md)
- [A dense sample avoiding one fixed pair-layer graph](dense-free-sample.md)
- [Extremal lower bound at the Hamming sampling orders](sampled-order-bound.md)

## Sources

- Claimed by OpenAI (unrefereed): OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), version updated August 6, 2026, Chapter 10 ("Compactness and degeneracy conjectures for extremal numbers") (not read; unverified).
- Claimed statement: as adapted in this repository, [Equality of the entropy window width and the certified width](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L2198-L2212), [Upper tail for retained vertices](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L5773-L5831), [Lower tail for retained edges](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L7121-L7202), [Pair-layer exclusion at the sampling radius](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L8369-L8391), [A dense retained host avoiding one fixed graph](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L8393-L8461), [Fixed-graph extremal bound at all sufficiently large sampled orders](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L8764-L8782).
- The only source given for this statement is OpenAI's published material (OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, August 6, 2026), which we have not read; we have not checked the statement against a source.
