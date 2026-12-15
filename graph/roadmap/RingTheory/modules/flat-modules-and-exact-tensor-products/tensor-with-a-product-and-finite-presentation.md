# Tensor product with a product and finite presentation

Let $R$ be a [commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) and let $M$ be an $R$-[module](../../../Algebra/modules/module.md). For a set $A$ and an $R$-module $N$, write $N^A$ for the direct product of $A$-indexed copies of $N$. The following are equivalent:

1. $M$ is [finitely presented](../nakayama-and-finite-modules/finite-presentation.md).
2. For every set $A$ and every family $(Q_{\alpha})_{\alpha \in A}$ of $R$-modules, the canonical map $M \otimes_R (\prod_{\alpha \in A} Q_{\alpha}) \to \prod_{\alpha \in A} (M \otimes_R Q_{\alpha})$, sending $x \otimes (q_{\alpha})_{\alpha}$ to $(x \otimes q_{\alpha})_{\alpha}$, of [tensor products](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md) is bijective.
3. For every $R$-module $Q$ and every set $A$, the canonical map $M \otimes_R Q^A \to (M \otimes_R Q)^A$ is bijective.
4. For every set $A$, the canonical map $M \otimes_R R^A \to M^A$ is bijective.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finite presentation of a module](../nakayama-and-finite-modules/finite-presentation.md)
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

- [Tensor product with a product and finite generation](tensor-with-a-product-and-finite-generation.md)
- [Tensor Pi Finite Factor bijective](../../../Algebra/categories-of-algebraic-structures/modules/tensor-products-and-module-products/tensor-pi-finite-factor-bijective.md)
- [Right exactness of tensoring: equality of image and kernel](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/right-exactness.md)

## Expansion

- Prove that for every set $A$ and every family of sequences $M'_{\alpha} \to M_{\alpha} \to M''_{\alpha}$ of $R$-modules, $\alpha \in A$, each exact at $M_{\alpha}$, the product sequence $\prod_{\alpha} M'_{\alpha} \to \prod_{\alpha} M_{\alpha} \to \prod_{\alpha} M''_{\alpha}$ is exact at $\prod_{\alpha} M_{\alpha}$ (stated without proof in The Stacks Project, proof of Proposition 10.89.3, Tag 059K).

## Sources

- The Stacks Project, *Algebra*, [Tag 059K](https://stacks.math.columbia.edu/tag/059K), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Proposition 10.89.3, the four equivalent conditions and their proof.
