# Replica constraint matrices

Let $G$ be a random [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the unit ball of a separable [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$. Let $(\sigma^\ell)_{\ell\ge1}$ be replicas sampled independently from $G$. Write $\langle\cdot\rangle$ for averaging with respect to $G^{\otimes\infty}$ and $\mathbb E$ for expectation over the randomness of $G$. Set $R_{\ell,\ell'}=\sigma^\ell\cdot\sigma^{\ell'}$ and $R^k=(R_{\ell,\ell'})_{\ell,\ell'\le k}$ for $k\ge1$.

Let $\mu$ be the distribution of $R_{1,2}$ under $\mathbb E G^{\otimes2}$, and let $q^*=\sup\operatorname{supp}\mu$, where $\operatorname{supp}$ denotes support.

Fix an integer $n\ge2$, a symmetric positive-semidefinite real matrix $A=(a_{\ell,\ell'})_{\ell,\ell'\le n}$ with $a_{\ell,\ell}=q^*$ for every $\ell\le n$, and $\varepsilon>0$.

For $x,a\in\mathbb R$, write $x\approx a$ when $x\in(a-\varepsilon,a+\varepsilon)$. Define $R^n\approx A$ to mean

$$
R_{\ell,\ell'}\in(a_{\ell,\ell'}-\varepsilon,a_{\ell,\ell'}+\varepsilon)
\qquad
\text{for all }1\le\ell,\ell'\le n\text{ with }\ell\ne\ell'.
$$

Its dependence on $\varepsilon$ is implicit. Define

$$
a_n^*=\max_{1\le\ell<n}a_{\ell,n}.
$$

## Depends on

- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Expansion

- Define a real symmetric $n\times n$ matrix $Q$ to be positive semidefinite when $v^{\top}Qv\ge0$ for every $v\in\mathbb R^n$ (used without definition in Panchenko 2013, Section 3).

## Sources

- D. Panchenko, "The Parisi ultrametricity conjecture", *Annals of Mathematics* 177 (2013), 383–393, Section 1 (random-measure notation) and Section 3 (definitions preceding Theorem 4), [doi:10.4007/annals.2013.177.1.8](https://doi.org/10.4007/annals.2013.177.1.8).
- Open author's copy: D. Panchenko, "The Parisi ultrametricity conjecture", [arXiv:1112.1003v2](https://arxiv.org/abs/1112.1003v2), Section 1 (random-measure notation) and Section 3 (definitions preceding Theorem 4).
