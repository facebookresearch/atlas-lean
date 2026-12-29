# Trace ideal of a tensor product with a projective factor

Let $R$ be a commutative ring with identity. For an $R$-module $X$, its **trace ideal** is

$$
\operatorname{tr}_R(X)=\sum_{\varphi\in\operatorname{Hom}_R(X,R)}\varphi(X).
$$

Each summand is an ideal of $R$; the sum consists of finite sums of values of $R$-linear maps from $X$ to $R$.

Take two $R$-modules $M$ and $N$, with $M$ projective and $N$ arbitrary. Set $J=\operatorname{tr}_R(M)$ and $J'=\operatorname{tr}_R(N)$. Then

$$
\operatorname{tr}_R(M\otimes_R N)=JJ'=J\cap J'.
$$

Here $JJ'$ denotes the ideal product. Neither module is assumed finitely generated.

## Depends on

- In the module formulation of [Range of a linear map as a subspace of its target](../../../Algebra/modules/range-linear-map.md), each functional has image an $R$-submodule of $R$, hence an [Ideal of a ring](../ideals-and-ideal-operations/ideal.md); the trace is the sum of these images, not the trace of an endomorphism.
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md) identifies functionals on $M\otimes_R N$ with $R$-bilinear maps from $M\times N$ to $R$.
- [Projectivity via a section of the canonical free cover](../../../Algebra/modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md), for the hypothesis that $M$ is projective.

## Proof depends on

- A projective $M$ is a direct summand up to isomorphism of a [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md) over $R$, with no finiteness restriction on its basis (§3, v2, p. 6).
- Theorem 3.1 (v2, p. 6) identifies $J$ with the ideal of the coordinates of elements of $M$ in a free module containing it as a direct summand, and gives $JM=M$.
- Theorem 3.4 (v2, p. 7) gives $\operatorname{tr}_S(M\otimes_R S)=JS$ for a ring map $R\to S$; with $S=R_{\mathfrak p}$ this applies to [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md) with $R\setminus\mathfrak p$ inverted.
- Corollary 3.5 (v2, pp. 7–8) deduces that $J$ is pure using [Kaplansky's theorem on projective modules over local rings](../../modules/kaplansky-projective-local-free.md) and the prime-local criterion for purity.
- In the proof of Corollary 3.6 (v2, p. 8), products of functionals give the inclusion from $JJ'$ into the tensor trace, evaluation in each variable puts that trace in $J\cap J'$, and the [Elementwise criterion for pure ideals](pure-iff-forall-exists-eq-mul.md) gives $J\cap J'=JJ'$.

## Expansion

Formalize the trace ideal using images of linear functionals, then prove the two ideal equalities with projectivity assumed only for the first tensor factor.

## Sources

- Abolfazl Tarizadeh, [*Some results on pure ideals and trace ideals of projective modules*](https://doi.org/10.1007/s40306-021-00451-0), *Acta Mathematica Vietnamica* **47** (2022), no. 2, 475–481. Locators for [arXiv:2002.10139v2](https://arxiv.org/abs/2002.10139v2): ring convention, p. 1; trace ideal and Theorem 3.1, p. 6; Theorem 3.4 and Corollary 3.5, pp. 7–8; Corollary 3.6 and proof, p. 8.
- Related: [Pure ideals, flat cyclic quotients and prime localization (#32826)](https://github.com/facebookresearch/atlas-lean/pull/32826) treats the equality of product and intersection for a pure ideal and an arbitrary ideal.
