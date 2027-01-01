# Vertex and edge tails under two-sided sampling

For $j,r\ge0$, sample $S$ in the bipartite Hamming host with retention probability $p=2^{-\beta j}$. Let $V=|S|$ and let $E$ count the edges of $G_{j,r}(S)$. Put $M=2^j$ and $B=\sum_{t=0}^{r}\binom jt$, the number of words in a radius-$r$ ball. The means are $\nu=\mathbb E[V]=2pM$ and $\mu=\mathbb E[E]=p^2MB$. The upper tail for vertices and the lower tail for edges satisfy

$$
\Pr(V\ge 3pM)\le\frac4\nu,\qquad
\Pr(E<\mu/2)\le\frac4\mu+\frac8{pM}.
$$

## Depends on

- [The retained bipartite Hamming host](retained-host.md)

## Proof depends on

- [Chebyshev's inequality](../../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)

## Sources

- Claimed by OpenAI (unrefereed): OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), version updated August 6, 2026, Chapter 10 ("Compactness and degeneracy conjectures for extremal numbers") (not read; unverified).
- Claimed statement: as adapted in this repository, [Mean retained vertex count](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L5500-L5509), [Mean retained edge count](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L6664-L6683), [Upper tail for retained vertices](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L5773-L5831), [Lower tail for retained edges](https://github.com/facebookresearch/atlas-lean/blob/27f7c26a18c2d1414c6a91d2c672ee0e391276ca/MathlibExt/Combinatorics/ErdosProblem146.lean#L7121-L7202).
- [Vertex mean](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15043-L15059)
- [Vertex count and expectation](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15180-L15212)
- [Vertex variance and upper tail](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15286-L15381)
- [Hamming ball size](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L15937-L15952)
- [Edge mean](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16202-L16231)
- [Edge count as an expectation](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16435-L16470)
- [Edge count in the induced graph](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16829-L16835)
- [Endpoint decomposition](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16270-L16313)
- [Edge variance](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16618-L16629)
- [Edge lower tail](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L16669-L16750)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
