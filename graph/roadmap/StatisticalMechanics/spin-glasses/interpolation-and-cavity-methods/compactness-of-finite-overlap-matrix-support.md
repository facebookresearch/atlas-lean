# Compactness of the finite overlap-matrix support

**Lemma (Panchenko, Section 3, p. 389, paragraph immediately after Theorem 4).** Let $H$ be a real separable [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md), and let $G$ be a random [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the closed unit ball $\{x\in H:\|x\|\le 1\}$ satisfying the [Ghirlanda–Guerra overlap identities](ghirlanda-guerra-identities.md). Fix an integer $n\ge 2$. Conditionally on $G$, draw independent replicas $\sigma^1,\ldots,\sigma^{n+1}$ with law $G$ and form the matrix

$$
R^{n+1}=(\sigma^i\cdot\sigma^j)_{1\le i,j\le n+1},
$$

where the dot denotes the inner product in $H$. Let $\mathbb E$ denote expectation over the randomness of $G$. The topological support of the law of $R^{n+1}$ under $\mathbb E G^{\otimes(n+1)}$, meaning the smallest closed set of full measure for this averaged law, is [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) in $\mathbb R^{(n+1)^2}$.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Ghirlanda–Guerra overlap identities](ghirlanda-guerra-identities.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)

## Sources

- D. Panchenko, “The Parisi ultrametricity conjecture,” *Annals of Mathematics* 177 (2013), 383–393, Section 1, p. 383 (overlap notation and sampling), and Section 3, p. 389 (compactness assertion immediately after Theorem 4, before (3.4)), [doi:10.4007/annals.2013.177.1.8](https://doi.org/10.4007/annals.2013.177.1.8).
- Open author's copy: D. Panchenko, “The Parisi ultrametricity conjecture,” [arXiv:1112.1003v2](https://arxiv.org/abs/1112.1003v2), Section 3, p. 6, paragraph immediately after Theorem 4, before (3.4).
