# The tensor product of two faithfully flat modules

For a commutative ring $R$ with identity, let $M$ and $N$ be faithfully flat $R$-modules. Their tensor product $M\otimes_R N$ is faithfully flat as an $R$-module.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Faithfully flat module](faithfully-flat-module.md)
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md), with the identity map of $R$ as the scalar homomorphism.

## Proof depends on

- [Faithful flatness tested on nonzero modules](faithful-flatness-and-nonzero-modules.md)
- [Flatness of a tensor product with scalars acting on the first factor](flatness-of-a-tensor-product.md), with both scalar rings equal to $R$.
- [Detecting whether the right tensor factor is nonzero](nonzero-right-tensor-factor.md), for each of the two faithfully flat factors.
- [Reassociating a tensor product of three modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/associativity.md), with an arbitrary test module as the third factor.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), Worldwide Center of Mathematics, edition of 1 September 2013, (1.1), p. 1, for the ring convention; (8.2) and (8.3), p. 48, for the tensor product and its universal property; (8.10), p. 50, for associativity with the two scalar rings equal; Exercise (9.4)(1)–(2) and (9.5), p. 55, with the solution on p. 188, for detecting zero modules; Exercise (9.10), p. 55, and its solution, p. 189, for faithful flatness of the tensor product.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`TensorProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Defs.lean#L69-L74) for the tensor product in the statement.
