# Tensor products of quotient modules

Let $U\subseteq M$ and $V\subseteq N$ be submodules over a commutative ring $R$. There is a linear equivalence from $(M/U)\otimes_R(N/V)$ to the quotient of $M\otimes_R N$ by the sum of the images of $U\otimes_R N$ and $M\otimes_R V$ under inclusion of $U$ into $M$ tensored with the identity on $N$, and the identity on $M$ tensored with inclusion of $V$ into $N$, respectively.

## Idea

Relations from either factor must disappear in the quotient. Taking the sum of their images removes both sets of relations without assuming that either tensor inclusion is injective.

## Statements

- [Imposing relations in both factors](imposing-relations-in-both-factors.md) (`TensorProduct.quotientTensorQuotientEquiv`)

## In Mathlib

- [`LinearMap.lTensor_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/RightExactness.lean#L116 "LinearMap.lTensor_surjective"): preservation of surjectivity under tensoring on the left.
