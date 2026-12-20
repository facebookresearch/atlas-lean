# Sphere support under the Ghirlanda–Guerra identities

Let $G$ be a random [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the unit ball of a separable [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$. Let $(\sigma^\ell)_{\ell\ge1}$ be replicas sampled independently from $G$. Write $\langle\cdot\rangle$ for averaging with respect to $G^{\otimes\infty}$ and $\mathbb E$ for expectation over the randomness of $G$. Set $R_{\ell,\ell'}=\sigma^\ell\cdot\sigma^{\ell'}$ and $R^k=(R_{\ell,\ell'})_{\ell,\ell'\le k}$ for $k\ge1$.

Assume the following form of the Ghirlanda–Guerra identities: for every integer $m\ge2$, every bounded [measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $u:\mathbb R^{m^2}\to\mathbb R$, and every bounded measurable $\psi:\mathbb R\to\mathbb R$,

$$
\mathbb E\langle u(R^m)\psi(R_{1,m+1})\rangle
=
\frac1m\mathbb E\langle u(R^m)\rangle\,\mathbb E\langle\psi(R_{1,2})\rangle
+
\frac1m\sum_{\ell=2}^{m}\mathbb E\langle u(R^m)\psi(R_{1,\ell})\rangle.
$$

Let $\mu$ be the distribution of $R_{1,2}$ under $\mathbb E G^{\otimes2}$, and set $q^*=\sup\operatorname{supp}\mu$, where $\operatorname{supp}$ denotes support.

With probability one over the randomness of $G$,

$$
\operatorname{supp}G
\subseteq
\{\sigma\in H:\|\sigma\|=\sqrt{q^*}\}.
$$

## Depends on

- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

None.

## Sources

- D. Panchenko, "The Parisi ultrametricity conjecture", *Annals of Mathematics* 177 (2013), 383–393, Section 1, paragraph following Theorem 1, [doi:10.4007/annals.2013.177.1.8](https://doi.org/10.4007/annals.2013.177.1.8).
- Open author's copy: D. Panchenko, "The Parisi ultrametricity conjecture", [arXiv:1112.1003v2](https://arxiv.org/abs/1112.1003v2), Section 1, paragraph following Theorem 1.
- D. Panchenko, "A connection between Ghirlanda–Guerra identities and ultrametricity", *Annals of Probability* 38 (2010), 327–347, [doi:10.1214/09-AOP484](https://doi.org/10.1214/09-AOP484), Theorem 2 and its proof.
