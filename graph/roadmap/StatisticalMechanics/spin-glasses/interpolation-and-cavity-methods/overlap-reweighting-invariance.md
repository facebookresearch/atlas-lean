# Invariance under overlap reweighting

Let $G$ be a random [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the unit ball of a separable Hilbert space $H$. Let $(\sigma^\ell)_{\ell\ge1}$ be replicas sampled independently from $G$. Write $\langle\cdot\rangle$ for averaging with respect to $G^{\otimes\infty}$ and $\mathbb E$ for expectation over the randomness of $G$. Set $R_{\ell,\ell'}=\sigma^\ell\cdot\sigma^{\ell'}$ and $R^k=(R_{\ell,\ell'})_{\ell,\ell'\le k}$ for $k\ge1$.

Assume the [Ghirlanda–Guerra identities](ghirlanda-guerra-identities.md) in the following random-measure form: for every integer $m\ge2$, every bounded measurable $u:\mathbb R^{m^2}\to\mathbb R$, and every bounded measurable $\psi:\mathbb R\to\mathbb R$,

$$
\mathbb E\langle u(R^m)\psi(R_{1,m+1})\rangle
=
\frac1m\mathbb E\langle u(R^m)\rangle\,\mathbb E\langle\psi(R_{1,2})\rangle
+
\frac1m\sum_{\ell=2}^{m}\mathbb E\langle u(R^m)\psi(R_{1,\ell})\rangle.
$$

Fix an integer $n\ge1$ and bounded [measurable functions](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f_1,\ldots,f_n:\mathbb R\to\mathbb R$. Let $F$ and $F_\ell$ be the [overlap reweighting functions](overlap-reweighting-functions.md).

**Theorem (Panchenko, Theorem 2).** For every bounded measurable $\Phi:\mathbb R^{n^2}\to\mathbb R$,

$$
\mathbb E\langle\Phi(R^n)\rangle
=
\mathbb E\left\langle
\frac{
\Phi(R^n)\exp\left(\sum_{\ell=1}^{n}F_\ell(\sigma^\ell,\sigma^1,\ldots,\sigma^n)\right)
}{
\left(\left\langle\exp F(\sigma,\sigma^1,\ldots,\sigma^n)\right\rangle_\sigma\right)^n
}
\right\rangle.
$$

Here $\langle\cdot\rangle_\sigma$ averages over $\sigma$ with law $G$, keeping $\sigma^1,\ldots,\sigma^n$ fixed. The outer replica average on the right averages over $\sigma^1,\ldots,\sigma^n$.

## Depends on

- [Ghirlanda–Guerra overlap identities](ghirlanda-guerra-identities.md)
- [Overlap reweighting functions](overlap-reweighting-functions.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): $H$ is a Hilbert space, assumed separable.
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Ghirlanda–Guerra overlap identities](ghirlanda-guerra-identities.md), in the bounded measurable form stated above.
- [Overlap reweighting functions](overlap-reweighting-functions.md)
- Panchenko, Section 2, proof of Theorem 2.

## Sources

- D. Panchenko, "The Parisi ultrametricity conjecture", *Annals of Mathematics* 177 (2013), 383–393, Sections 1–2, Theorem 2, [doi:10.4007/annals.2013.177.1.8](https://doi.org/10.4007/annals.2013.177.1.8).
- Open author's copy: D. Panchenko, "The Parisi ultrametricity conjecture", [arXiv:1112.1003v2](https://arxiv.org/abs/1112.1003v2), Sections 1–2, Theorem 2.
