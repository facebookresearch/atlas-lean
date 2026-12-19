# Tensoring matrices by the Kronecker rule

Let $I,J,K,L$ be four finite index types with decidable equality. Let $R$ be a commutative semiring, $S$ an $R$-algebra, $M$ an $S$-module with compatible $R$-action, and $N$ an $R$-module. Write $\operatorname{Mat}_{I,J}(M)$ for matrices with rows indexed by $I$, columns by $J$ and entries in $M$. The Kronecker tensor construction gives an $S$-linear equivalence from $\operatorname{Mat}_{I,J}(M)\otimes_R\operatorname{Mat}_{K,L}(N)$ to $\operatorname{Mat}_{I\times K,J\times L}(M\otimes_R N)$.

## Idea

Pairing the two row labels and two column labels keeps track of all four original indices. This is the coordinate arrangement behind the Kronecker product.

## Statements

- [Entries of a tensor product of matrix spaces](entries-of-a-tensor-product-of-matrix-spaces.md)

## In Mathlib

- [`kroneckerTMulLinearEquiv_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MatrixAlgebra.lean#L56 "kroneckerTMulLinearEquiv_tmul"): on a pure tensor of matrices, each output entry is the tensor of the two corresponding entries.
