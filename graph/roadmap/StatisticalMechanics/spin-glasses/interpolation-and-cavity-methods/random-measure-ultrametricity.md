# Ultrametricity for random measures satisfying the Ghirlanda–Guerra identities

Let $G$ be a random [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the unit ball of a separable Hilbert space $H$. Let $(\sigma^\ell)_{\ell\ge1}$ be replicas sampled independently from $G$. Write $\langle\cdot\rangle$ for averaging with respect to $G^{\otimes\infty}$ and $\mathbb E$ for expectation over the randomness of $G$. Set $R_{\ell,\ell'}=\sigma^\ell\cdot\sigma^{\ell'}$ and $R^k=(R_{\ell,\ell'})_{\ell,\ell'\le k}$ for $k\ge1$.

Assume the [Ghirlanda–Guerra identities](ghirlanda-guerra-identities.md) in the following random-measure form: for every integer $m\ge2$, every bounded measurable $u:\mathbb R^{m^2}\to\mathbb R$, and every bounded measurable $\psi:\mathbb R\to\mathbb R$,

$$
\mathbb E\langle u(R^m)\psi(R_{1,m+1})\rangle
=
\frac1m\mathbb E\langle u(R^m)\rangle\,\mathbb E\langle\psi(R_{1,2})\rangle
+
\frac1m\sum_{\ell=2}^{m}\mathbb E\langle u(R^m)\psi(R_{1,\ell})\rangle.
$$

Let $I$ denote an indicator.

**Theorem (Panchenko, Theorem 1).** The overlap distribution is ultrametric:

$$
\mathbb E\left\langle
I\left(R_{1,2}\ge\min(R_{1,3},R_{2,3})\right)
\right\rangle=1.
$$

## Depends on

- [Ghirlanda–Guerra overlap identities](ghirlanda-guerra-identities.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): $H$ is a Hilbert space, assumed separable.
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Replica extension](replica-extension.md): Theorem 4.
- [Exact replica extension in the overlap support](replica-extension-in-support.md)
- [Sphere support under the Ghirlanda–Guerra identities](overlap-sphere-support.md)
- Repeated replica extension and construction of three replica groups, Panchenko, Section 3, proof of Theorem 1.
- The barycenter contradiction, Panchenko, Section 3, proof of Theorem 1.

## Expansion

Resolve the [sphere-support proof dependency](overlap-sphere-support.md) cited in Section 1 from Theorem 2 of D. Panchenko, "A connection between Ghirlanda–Guerra identities and ultrametricity", *Annals of Probability* 38 (2010), 327–347. The Section 3 proof uses [replica extension](replica-extension.md), its [support consequence](replica-extension-in-support.md), repeated extension to three replica groups, and the barycenter contradiction.

## Sources

- D. Panchenko, "The Parisi ultrametricity conjecture", *Annals of Mathematics* 177 (2013), 383–393, Section 1, Theorem 1, and Section 3, proof of Theorem 1, [doi:10.4007/annals.2013.177.1.8](https://doi.org/10.4007/annals.2013.177.1.8).
- Open author's copy: D. Panchenko, "The Parisi ultrametricity conjecture", [arXiv:1112.1003v2](https://arxiv.org/abs/1112.1003v2), Section 1, Theorem 1, and Section 3, proof of Theorem 1.
