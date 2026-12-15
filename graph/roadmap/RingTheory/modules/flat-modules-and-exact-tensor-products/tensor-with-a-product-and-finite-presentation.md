# Tensor product with a product and finite presentation

Let $R$ be a commutative ring with identity and let $M$ be an $R$-module. The following are equivalent:

1. $M$ is finitely presented.
2. For every set $A$ and every family $(Q_{\alpha})_{\alpha \in A}$ of $R$-modules, the canonical map $M \otimes_R (\prod_{\alpha \in A} Q_{\alpha}) \to \prod_{\alpha \in A} (M \otimes_R Q_{\alpha})$ is bijective.
3. For every $R$-module $Q$ and every set $A$, the canonical map $M \otimes_R Q^A \to (M \otimes_R Q)^A$ is bijective.
4. For every set $A$, the canonical map $M \otimes_R R^A \to M^A$ is bijective.

Here $R^A$, $Q^A$ and $M^A$ denote the direct products of $A$-indexed copies of $R$, $Q$ and $M$ respectively. The sets $A$ range over arbitrary sets, including the empty set, and the families in (2) include the empty family.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finite presentation of a module](../nakayama-and-finite-modules/finite-presentation.md)
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

- [Finite presentation of a module](../nakayama-and-finite-modules/finite-presentation.md)
- [Finitely generated module](../finitely-generated-module.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Tensor product with a product and finite generation](tensor-with-a-product-and-finite-generation.md)

## Expansion

- Prove that for every nonnegative integer $k$ and every family $(Q_{\alpha})_{\alpha \in A}$ of $R$-modules, the canonical map $R^k \otimes_R (\prod_{\alpha \in A} Q_{\alpha}) \to \prod_{\alpha \in A} (R^k \otimes_R Q_{\alpha})$ is an isomorphism (used without proof in The Stacks Project, *Algebra*, Proposition 10.89.3, proof of (1) implies (2)).
- Prove that for every presentation $R^m \to R^n \to M$ and every family $(Q_{\alpha})_{\alpha \in A}$ of $R$-modules, the sequences $R^m \otimes_R (\prod_{\alpha} Q_{\alpha}) \to R^n \otimes_R (\prod_{\alpha} Q_{\alpha}) \to M \otimes_R (\prod_{\alpha} Q_{\alpha}) \to 0$ and $\prod_{\alpha} (R^m \otimes_R Q_{\alpha}) \to \prod_{\alpha} (R^n \otimes_R Q_{\alpha}) \to \prod_{\alpha} (M \otimes_R Q_{\alpha}) \to 0$ are exact (used without proof in The Stacks Project, *Algebra*, Proposition 10.89.3, proof of (1) implies (2)).
- Prove that for every short exact sequence $0 \to K \to F \to M \to 0$ of $R$-modules and every set $A$, the sequences $K \otimes_R R^A \to F \otimes_R R^A \to M \otimes_R R^A \to 0$ and $0 \to K^A \to F^A \to M^A \to 0$ are exact (used without proof in The Stacks Project, *Algebra*, Proposition 10.89.3, proof of (4) implies (1)).
- Prove that for every finite free $R$-module $F$ and every set $A$, the canonical map $F \otimes_R R^A \to F^A$ is an isomorphism (used without proof in The Stacks Project, *Algebra*, Proposition 10.89.3, proof of (4) implies (1)).

## Sources

- The Stacks Project, *Algebra*, [Tag 059K](https://stacks.math.columbia.edu/tag/059K), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Proposition 10.89.3, the four equivalent conditions and their proof.
