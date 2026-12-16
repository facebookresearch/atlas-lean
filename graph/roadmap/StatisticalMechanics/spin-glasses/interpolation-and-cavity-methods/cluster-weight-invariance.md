# Cluster-weight invariance

Let $G$ be a random [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the unit ball of a separable [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$. Let $(\sigma^\ell)_{\ell\ge1}$ be replicas sampled independently from $G$. Write $\langle\cdot\rangle$ for averaging with respect to $G^{\otimes\infty}$ and $\mathbb E$ for expectation over the randomness of $G$. Set $R_{\ell,\ell'}=\sigma^\ell\cdot\sigma^{\ell'}$ and $R^k=(R_{\ell,\ell'})_{\ell,\ell'\le k}$ for $k\ge1$.

Assume the following form of the Ghirlanda–Guerra identities: for every integer $m\ge2$, every bounded measurable $u:\mathbb R^{m^2}\to\mathbb R$, and every bounded measurable $\psi:\mathbb R\to\mathbb R$,

$$
\mathbb E\langle u(R^m)\psi(R_{1,m+1})\rangle
=
\frac1m\mathbb E\langle u(R^m)\rangle\,\mathbb E\langle\psi(R_{1,2})\rangle
+
\frac1m\sum_{\ell=2}^{m}\mathbb E\langle u(R^m)\psi(R_{1,\ell})\rangle.
$$

Fix an integer $n\ge1$ and bounded [measurable functions](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f_1,\ldots,f_n:\mathbb R\to\mathbb R$, with [overlap reweighting functions](overlap-reweighting-functions.md) $F$ and $F_\ell$. Let $\mathcal A$ be a finite index set and $(B_\alpha)_{\alpha\in\mathcal A}$ a [partition](../../../SetTheory/sets-functions-relations/set-partition.md) of $H$, depending on $\sigma^1,\ldots,\sigma^n$, such that each $I(\sigma\in B_\alpha)$ is measurable in $R^n$ and $(\sigma\cdot\sigma^\ell)_{\ell\le n}$; $I$ denotes an indicator. Define $W_\alpha=G(B_\alpha)$, $W=(W_\alpha)_{\alpha\in\mathcal A}$, and $T(W)$ by the [cluster-weight transformation](cluster-weight-transformation.md).

For every bounded measurable function $\varphi:\mathbb R^{n^2}\times\mathbb R^{|\mathcal A|}\to\mathbb R$,

$$
\mathbb E\langle\varphi(R^n,W)\rangle
=
\mathbb E\left\langle
\frac{
\varphi(R^n,T(W))\exp\left(\sum_{\ell=1}^{n}F_\ell(\sigma^\ell,\sigma^1,\ldots,\sigma^n)\right)
}{
\left(\left\langle\exp F(\sigma,\sigma^1,\ldots,\sigma^n)\right\rangle_\sigma\right)^n
}
\right\rangle.
$$

The denominator average is over $\sigma$ with law $G$, keeping the first $n$ replicas fixed. The outer replica average on the right is over those first $n$ replicas.

## Depends on

- [Overlap reweighting functions](overlap-reweighting-functions.md)
- [Cluster weights and their reweighting transformation](cluster-weight-transformation.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)

## Proof depends on

- [Invariance under overlap reweighting](overlap-reweighting-invariance.md)

## Sources

- D. Panchenko, "The Parisi ultrametricity conjecture", *Annals of Mathematics* 177 (2013), 383–393, Sections 1–2, Theorem 3, [doi:10.4007/annals.2013.177.1.8](https://doi.org/10.4007/annals.2013.177.1.8).
- Open author's copy: D. Panchenko, "The Parisi ultrametricity conjecture", [arXiv:1112.1003v2](https://arxiv.org/abs/1112.1003v2), Sections 1–2, Theorem 3.
