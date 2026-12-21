# Cluster weights and their reweighting transformation

Let $G$ be a random [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md) on the unit ball of a separable [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) $H$. Let $(\sigma^\ell)_{\ell\ge1}$ be replicas sampled independently from $G$. Write $\langle\cdot\rangle$ for averaging with respect to $G^{\otimes\infty}$ and $\mathbb E$ for expectation over the randomness of $G$. Set $R_{\ell,\ell'}=\sigma^\ell\cdot\sigma^{\ell'}$ and $R^k=(R_{\ell,\ell'})_{\ell,\ell'\le k}$ for $k\ge1$.

Fix an integer $n\ge1$ and bounded [measurable functions](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f_1,\ldots,f_n:\mathbb R\to\mathbb R$. Let $F$ be the [overlap reweighting function](overlap-reweighting-functions.md).

Let $\mathcal A$ be a finite index set. Given $\sigma^1,\ldots,\sigma^n$, let $(B_\alpha)_{\alpha\in\mathcal A}$ be a [partition](../../../SetTheory/sets-functions-relations/set-partition.md) of $H$ such that each indicator $I_{B_\alpha}(\sigma)=I(\sigma\in B_\alpha)$ is a measurable function of $R^n$ and $(\sigma\cdot\sigma^\ell)_{\ell\le n}$. Here $I$ denotes an indicator. The partition hypothesis requires the sets to be pairwise disjoint and their union to equal $H$; it cannot hold for $\mathcal A=\varnothing$.

Define the weights and their transformation by

$$
W_\alpha=W_\alpha(\sigma^1,\ldots,\sigma^n)=G(B_\alpha),
\qquad
W=(W_\alpha)_{\alpha\in\mathcal A},
$$

$$
T(W)_\alpha
=
\frac{
\left\langle I_{B_\alpha}(\sigma)\exp F(\sigma,\sigma^1,\ldots,\sigma^n)\right\rangle_\sigma
}{
\left\langle\exp F(\sigma,\sigma^1,\ldots,\sigma^n)\right\rangle_\sigma
},
\qquad \alpha\in\mathcal A.
$$

The average $\langle\cdot\rangle_\sigma$ is over $\sigma$ with law $G$, for fixed $\sigma^1,\ldots,\sigma^n$.

## Depends on

- [Overlap reweighting functions](overlap-reweighting-functions.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)

## Proof depends on

None.

## Sources

- D. Panchenko, "The Parisi ultrametricity conjecture", *Annals of Mathematics* 177 (2013), 383–393, Section 1 (random-measure notation) and Section 2 (definitions preceding Theorem 3), [doi:10.4007/annals.2013.177.1.8](https://doi.org/10.4007/annals.2013.177.1.8).
- Open author's copy: D. Panchenko, "The Parisi ultrametricity conjecture", [arXiv:1112.1003v2](https://arxiv.org/abs/1112.1003v2), Section 1 (random-measure notation) and Section 2 (definitions preceding Theorem 3).
