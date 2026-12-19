# Indexed tensor products of direct sums

For finitely many factors over a commutative semiring, suppose factor $i$ is the direct sum of modules $M_{ij}$ indexed by $j$. The tensor product of those direct sums is linearly equivalent to the direct sum over all choices $p$ of one index per factor, whose $p$th summand is the tensor product of the $M_{i,p(i)}$.

## Idea

This is the module version of expanding a product of sums: a term remembers one choice at every position, rather than one common choice for all positions.

## Statements

- [Expanding by choices of one summand per factor](expanding-by-choices-of-one-summand-per-factor.md) (`PiTensorProduct.ofDirectSumEquiv`)

## In Mathlib

- [The expansion for dependent finitely supported functions (`PiTensorProduct.ofDFinsuppEquiv`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/PiTensorProduct/DFinsupp.lean#L36 "PiTensorProduct.ofDFinsuppEquiv").
- [The expansion for finitely supported functions (`PiTensorProduct.ofFinsuppEquiv`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/PiTensorProduct/Finsupp.lean#L34 "PiTensorProduct.ofFinsuppEquiv").
