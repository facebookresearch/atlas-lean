# Tensor products distribute over direct sums

Let $R$ be a commutative semiring and $S$ an $R$-algebra. Let $(M_i)$ be $S$-modules with compatible $R$-action and $(N_j)$ be $R$-modules, with decidable equality of the two index types. Tensoring their direct sums over $R$ gives an $S$-module linearly equivalent to the direct sum of $M_i\otimes_R N_j$ over all pairs $(i,j)$.

## Idea

A vector in a direct sum has only finitely many nonzero components. Expanding two such vectors bilinearly therefore produces a finite table of component tensors.

## Statements

- [A summand for every pair of indices](a-summand-for-every-pair-of-indices.md) (`TensorProduct.directSum`)

## In Mathlib

- [Extracting finitely supported coordinates from the left factor (`TensorProduct.finsuppLeft`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/DirectSum/Finsupp.lean#L54 "TensorProduct.finsuppLeft").
- [Transporting an internal direct-sum decomposition through tensoring (`DirectSum.tensorDecomposition`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Decomposition.lean#L122 "DirectSum.tensorDecomposition").
- [Distributing over a finite product in the right factor (`TensorProduct.piRight`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Pi.lean#L89 "TensorProduct.piRight").
- [The binary product comparison on the right (`TensorProduct.prodRight`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Prod.lean#L39 "TensorProduct.prodRight").
