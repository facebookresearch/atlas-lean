# Replica extension

Let $G$ be a random [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the unit ball of a separable Hilbert space $H$. Let $(\sigma^\ell)_{\ell\ge1}$ be replicas sampled independently from $G$. Write $\langle\cdot\rangle$ for averaging with respect to $G^{\otimes\infty}$ and $\mathbb E$ for expectation over the randomness of $G$. Set $R_{\ell,\ell'}=\sigma^\ell\cdot\sigma^{\ell'}$ and $R^k=(R_{\ell,\ell'})_{\ell,\ell'\le k}$ for $k\ge1$.

Assume the [Ghirlanda–Guerra identities](ghirlanda-guerra-identities.md) in the following random-measure form: for every integer $m\ge2$, every bounded measurable $u:\mathbb R^{m^2}\to\mathbb R$, and every bounded measurable $\psi:\mathbb R\to\mathbb R$,

$$
\mathbb E\langle u(R^m)\psi(R_{1,m+1})\rangle
=
\frac1m\mathbb E\langle u(R^m)\rangle\,\mathbb E\langle\psi(R_{1,2})\rangle
+
\frac1m\sum_{\ell=2}^{m}\mathbb E\langle u(R^m)\psi(R_{1,\ell})\rangle.
$$

Let $\mu$ be the distribution of $R_{1,2}$ under $\mathbb E G^{\otimes2}$ and $q^*=\sup\operatorname{supp}\mu$, where $\operatorname{supp}$ denotes support. Fix an integer $n\ge2$, a symmetric positive-semidefinite matrix $A=(a_{\ell,\ell'})_{\ell,\ell'\le n}$ with diagonal $q^*$, and $\varepsilon>0$. Use the [replica constraint notation](replica-constraint-matrices.md): $x\approx a$ means $x\in(a-\varepsilon,a+\varepsilon)$, $R^n\approx A$ constrains every off-diagonal overlap, and $a_n^*=\max_{1\le\ell<n}a_{\ell,n}$. Let $I$ denote an indicator.

**Theorem (Panchenko, Theorem 4).** If

$$
\mathbb E\langle I(R^n\approx A)\rangle>0
\qquad\text{and}\qquad
a_n^*+\varepsilon<q^*,
$$

then

$$
\mathbb E\left\langle
I\left(
R^n\approx A,\ 
R_{\ell,n+1}\approx a_{\ell,n}\text{ for all }1\le\ell<n,\ 
R_{n,n+1}<a_n^*+\varepsilon
\right)
\right\rangle>0.
$$

The commas inside $I$ denote conjunction of the listed constraints.

## Depends on

- [Ghirlanda–Guerra overlap identities](ghirlanda-guerra-identities.md)
- [Replica constraint matrices](replica-constraint-matrices.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): $H$ is a Hilbert space, assumed separable.
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Cluster-weight invariance](cluster-weight-invariance.md): Theorem 3.
- [Sphere support under the Ghirlanda–Guerra identities](overlap-sphere-support.md)
- Panchenko, Section 3, proof of Theorem 4.

## Expansion

Resolve the [sphere-support proof dependency](overlap-sphere-support.md), cited in Section 1 from Theorem 2 of Panchenko's "A connection between Ghirlanda–Guerra identities and ultrametricity".

## Sources

- D. Panchenko, "The Parisi ultrametricity conjecture", *Annals of Mathematics* 177 (2013), 383–393, Sections 1 and 3, Theorem 4, [doi:10.4007/annals.2013.177.1.8](https://doi.org/10.4007/annals.2013.177.1.8).
- Open author's copy: D. Panchenko, "The Parisi ultrametricity conjecture", [arXiv:1112.1003v2](https://arxiv.org/abs/1112.1003v2), Sections 1 and 3, Theorem 4.
