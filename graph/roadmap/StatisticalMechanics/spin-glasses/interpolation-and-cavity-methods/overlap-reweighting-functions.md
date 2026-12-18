# Overlap reweighting functions

Let $G$ be a random [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the unit ball of a separable [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$. Let $(\sigma^\ell)_{\ell\ge1}$ be replicas sampled independently from $G$. Write $\langle\cdot\rangle$ for averaging with respect to $G^{\otimes\infty}$ and $\mathbb E$ for expectation over the randomness of $G$. Set $R_{\ell,\ell'}=\sigma^\ell\cdot\sigma^{\ell'}$ and $R^k=(R_{\ell,\ell'})_{\ell,\ell'\le k}$ for $k\ge1$.

Fix an integer $n\ge1$ and bounded [measurable functions](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f_1,\ldots,f_n:\mathbb R\to\mathbb R$. For $\sigma,\sigma^1,\ldots,\sigma^n\in H$, define

$$
F(\sigma,\sigma^1,\ldots,\sigma^n)
=
\sum_{\ell=1}^{n}f_\ell(\sigma\cdot\sigma^\ell).
$$

For $1\le\ell\le n$, define

$$
F_\ell(\sigma,\sigma^1,\ldots,\sigma^n)
=
F(\sigma,\sigma^1,\ldots,\sigma^n)
-f_\ell(\sigma\cdot\sigma^\ell)
+\mathbb E\langle f_\ell(R_{1,2})\rangle.
$$

For $\ell\ge n+1$, define $F_\ell(\sigma,\sigma^1,\ldots,\sigma^n)=F(\sigma,\sigma^1,\ldots,\sigma^n)$.

## Depends on

- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

None.

## Sources

- D. Panchenko, "The Parisi ultrametricity conjecture", *Annals of Mathematics* 177 (2013), 383–393, Section 1 (random-measure notation) and Section 2 (definitions preceding Theorem 2), [doi:10.4007/annals.2013.177.1.8](https://doi.org/10.4007/annals.2013.177.1.8).
- Open author's copy: D. Panchenko, "The Parisi ultrametricity conjecture", [arXiv:1112.1003v2](https://arxiv.org/abs/1112.1003v2), Section 1 (random-measure notation) and Section 2 (definitions preceding Theorem 2).
