# A dense sample avoiding one fixed pair-layer graph

There are integers $m\ge4$ and $d>0$ with $dW/2>1$ such that for every sufficiently large $j$ some retained set $S$ satisfies all three conditions at once:

- $G_{j,r_j}(S)$ contains no copy of the pair-layer graph of initial order $m$ and depth $d$;
- $|S|<3p_j2^j$;
- $G_{j,r_j}(S)$ has at least $\mu_j/2$ edges, where $\mu_j$ is the expected number of retained edges at radius $r_j=\lfloor\tau j\rfloor$.

The set $S$ may depend on $j$; the forbidden graph does not.

## Depends on

- [The entropy window for Hamming sampling](entropy-window.md)
- [Pair-layer graphs](../pair-layer-graphs.md)
- [The retained bipartite Hamming host](retained-host.md)

## Proof depends on

- [Excluding a pair-layer copy from the retained host](layer-exclusion.md)
- [Vertex and edge tails under two-sided sampling](sampling-tails.md)

## Sources

- Claimed by OpenAI (unrefereed): OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), version updated August 6, 2026, Chapter 10 ("Compactness and degeneracy conjectures for extremal numbers") (not read; unverified).
- Claimed statement: as adapted in this repository, [A dense retained host avoiding one fixed graph](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L8393-L8461).
- [Choice of fixed parameters for the actual layers](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15789-L15815)
- [Union bound over sides and layers](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15678-L15699)
- [Failure bound and its limit](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17790-L17830)
- [Joint failure event and its estimate](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17832-L17859)
- [Union of the three failures](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17876-L17898)
- [Existence of a common retained set](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L17939-L18007)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
