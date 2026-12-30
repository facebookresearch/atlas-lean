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

- [Trace ideal of a module](../../modules/nakayama-and-finite-modules/trace-ideals-and-central-endomorphisms/trace-ideal-of-a-module.md)
- In the module formulation of [Range of a linear map as a subspace of its target](../../../Algebra/modules/range-linear-map.md), each functional has image an $R$-submodule of $R$, hence an [Ideal of a ring](../ideals-and-ideal-operations/ideal.md); the trace is the sum of these images, not the trace of an endomorphism.
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md) identifies functionals on $M\otimes_R N$ with $R$-bilinear maps from $M\times N$ to $R$.
- [Projectivity via a section of the canonical free cover](../../../Algebra/modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md), for the hypothesis that $M$ is projective.

## Proof depends on

- [Trace ideal of a module](../../modules/nakayama-and-finite-modules/trace-ideals-and-central-endomorphisms/trace-ideal-of-a-module.md)
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md), for the product of two functionals, which gives $JJ'\subseteq\operatorname{tr}_R(M\otimes_RN)$, and for the functionals in one variable, which give $\operatorname{tr}_R(M\otimes_RN)\subseteq J\cap J'$ (proof of Corollary 3.6, v2, p. 8)
- [The trace ideal of a projective module is pure](trace-ideal-of-a-projective-module-is-pure.md), for $J\cap J'=JJ'$ (Theorem 3.1 and Corollary 3.5, v2, pp. 6–8)

## Sources

- Abolfazl Tarizadeh, [*Some results on pure ideals and trace ideals of projective modules*](https://doi.org/10.1007/s40306-021-00451-0), *Acta Mathematica Vietnamica* **47** (2022), no. 2, 475–481. Locators for [arXiv:2002.10139v2](https://arxiv.org/abs/2002.10139v2): ring convention, p. 1; trace ideal and Theorem 3.1, p. 6; Theorem 3.4 and Corollary 3.5, pp. 7–8; Corollary 3.6 and proof, p. 8.
- Related: [Pure ideals, flat cyclic quotients and prime localization (#32826)](https://github.com/facebookresearch/atlas-lean/pull/32826) treats the equality of product and intersection for a pure ideal and an arbitrary ideal.
