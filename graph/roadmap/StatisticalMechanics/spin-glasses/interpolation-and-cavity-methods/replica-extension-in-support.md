# Exact replica extension in the overlap support

Let $G$ be a random [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the unit ball of a separable [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$. Let $(\sigma^\ell)_{\ell\ge1}$ be replicas sampled independently from $G$. Write $\langle\cdot\rangle$ for averaging with respect to $G^{\otimes\infty}$ and $\mathbb E$ for expectation over the randomness of $G$. Set $R_{\ell,\ell'}=\sigma^\ell\cdot\sigma^{\ell'}$ and $R^k=(R_{\ell,\ell'})_{\ell,\ell'\le k}$ for $k\ge1$.

Assume the following form of the Ghirlanda–Guerra identities: for every integer $m\ge2$, every bounded [measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $u:\mathbb R^{m^2}\to\mathbb R$, and every bounded measurable $\psi:\mathbb R\to\mathbb R$,

$$
\mathbb E\langle u(R^m)\psi(R_{1,m+1})\rangle
=
\frac1m\mathbb E\langle u(R^m)\rangle\,\mathbb E\langle\psi(R_{1,2})\rangle
+
\frac1m\sum_{\ell=2}^{m}\mathbb E\langle u(R^m)\psi(R_{1,\ell})\rangle.
$$

Let $\mu$ be the distribution of $R_{1,2}$ under $\mathbb E G^{\otimes2}$ and $q^*=\sup\operatorname{supp}\mu$, where $\operatorname{supp}$ denotes support. Fix an integer $n\ge2$ and a symmetric positive-semidefinite matrix $A=(a_{\ell,\ell'})_{\ell,\ell'\le n}$ with diagonal $q^*$. Set $a_n^*=\max_{1\le\ell<n}a_{\ell,n}$ as in [replica constraint matrices](replica-constraint-matrices.md).

Suppose $A$ belongs to the support of the distribution of $R^n$ under $\mathbb E G^{\otimes\infty}$ and $a_n^*<q^*$. The support condition means that $\mathbb E\langle I(R^n\approx A)\rangle>0$ for every $\varepsilon>0$, with $I$ the indicator and $\approx$ using the corresponding open $\varepsilon$-intervals on off-diagonal entries.

There exists a matrix $A'=(a'_{\ell,\ell'})_{\ell,\ell'\le n+1}$ in the support of the distribution of $R^{n+1}$ under $\mathbb E G^{\otimes\infty}$ such that

$$
a'_{\ell,\ell'}=a_{\ell,\ell'}
\quad(1\le\ell,\ell'\le n),
$$

$$
a'_{\ell,n+1}=a_{\ell,n}
\quad(1\le\ell<n),
\qquad
a'_{n,n+1}\le a_n^*.
$$

## Depends on

- [Replica constraint matrices](replica-constraint-matrices.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Replica extension](replica-extension.md)
- [Sphere support under the Ghirlanda–Guerra identities](overlap-sphere-support.md)

## Expansion

- Prove that the support of the distribution of the overlap matrix $(R_{\ell,\ell'})_{\ell,\ell'\le n+1}$ under $\mathbb E G^{\otimes\infty}$ is [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) (stated without proof in Panchenko, 2015, arXiv:1112.1003v2, Section 3, paragraph following Theorem 4).

## Sources

- D. Panchenko, "The Parisi ultrametricity conjecture", *Annals of Mathematics* 177 (2013), 383–393, Sections 1 and 3, support-extension consequence immediately following Theorem 4, [doi:10.4007/annals.2013.177.1.8](https://doi.org/10.4007/annals.2013.177.1.8).
- Open author's copy: D. Panchenko, "The Parisi ultrametricity conjecture", [arXiv:1112.1003v2](https://arxiv.org/abs/1112.1003v2), Sections 1 and 3, support-extension consequence immediately following Theorem 4.
- arXiv:1112.1003v2 (2015), read; published as *Annals of Mathematics* 177 (2013), 383–393.
