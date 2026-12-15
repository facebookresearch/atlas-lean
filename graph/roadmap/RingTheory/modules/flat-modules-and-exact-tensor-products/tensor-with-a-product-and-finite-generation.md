# Tensor product with a product and finite generation

Let $R$ be a commutative ring with identity and let $M$ be an $R$-module. The following are equivalent:

1. $M$ is finitely generated.
2. For every set $A$ and every family $(Q_{\alpha})_{\alpha \in A}$ of $R$-modules, the canonical map $M \otimes_R (\prod_{\alpha \in A} Q_{\alpha}) \to \prod_{\alpha \in A} (M \otimes_R Q_{\alpha})$ is surjective.
3. For every $R$-module $Q$ and every set $A$, the canonical map $M \otimes_R Q^A \to (M \otimes_R Q)^A$ is surjective.
4. For every set $A$, the canonical map $M \otimes_R R^A \to M^A$ is surjective.

Here $R^A$, $Q^A$ and $M^A$ denote the direct products of $A$-indexed copies of $R$, $Q$ and $M$ respectively. The sets $A$ range over arbitrary sets, including the empty set, and the families in (2) include the empty family.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finitely generated module](../finitely-generated-module.md)
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Proof depends on

- [Finitely generated module](../finitely-generated-module.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Expansion

- Prove that for every nonnegative integer $n$ and every family $(Q_{\alpha})_{\alpha \in A}$ of $R$-modules, the canonical map $R^n \otimes_R (\prod_{\alpha \in A} Q_{\alpha}) \to \prod_{\alpha \in A} (R^n \otimes_R Q_{\alpha})$ is an isomorphism (used without proof in The Stacks Project, *Algebra*, Proposition 10.89.2, proof of (1) implies (2)).
- Prove that for every surjection $R^n \to M$, the induced maps $R^n \otimes_R (\prod_{\alpha} Q_{\alpha}) \to M \otimes_R (\prod_{\alpha} Q_{\alpha})$ and $\prod_{\alpha} (R^n \otimes_R Q_{\alpha}) \to \prod_{\alpha} (M \otimes_R Q_{\alpha})$ are surjective (used without proof in The Stacks Project, *Algebra*, Proposition 10.89.2, proof of (1) implies (2)).

## Sources

- The Stacks Project, *Algebra*, [Tag 059J](https://stacks.math.columbia.edu/tag/059J), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Proposition 10.89.2, the four equivalent conditions and their proof.
