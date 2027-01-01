# A faithfully flat summand suffices in a direct sum of flat modules

Let $R$ be a commutative ring with identity and $(M_i)_{i\in I}$ a family of flat $R$-modules. If there exists $j\in I$ such that $M_j$ is faithfully flat over $R$, then $\bigoplus_{i\in I}M_i$ is faithfully flat over $R$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../../Algebra/modules/module.md)
- [Faithfully flat module](faithfully-flat-module.md)
- [External direct sum](../../../../Algebra/graded-structures/the-external-direct-sum/statement.md). With coordinatewise scalars this is the finite-support submodule of the product.

## Proof depends on

- [Flatness of a direct sum is tested on its summands](flatness-of-a-direct-sum.md)
- [Faithful flatness tested on nonzero modules](faithful-flatness-and-nonzero-modules.md)
- [Tensoring distributes over an indexed direct sum](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md)
- [Interchanging the two factors of a tensor product](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/symmetry.md)

## Remarks

For the nonzero-module test with the sum in the left tensor factor, the relevant isomorphism is [TensorProduct.directSumLeft](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/DirectSum/TensorProduct.lean#L68 "TensorProduct.directSumLeft").

## Related results

- [Tensoring distributes over an indexed direct sum](https://github.com/facebookresearch/atlas-lean/blob/45a239f9e38871428b032664cb8cdd47ba24c958/graph/roadmap/LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/direct-sums.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Lemma (9.6), second assertion and proof, p. 55.
  For the direct sum see (4.15), pp. 21–22, with the ring convention in (1.1), p. 1 (PDF sha256 `d3273e492ae9f1fd26d05c54755e20cd5b2707975a3857be3ab31ae11a8376fc`).
