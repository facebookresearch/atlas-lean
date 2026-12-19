# Tensor products of modules

The tensor product of modules $M,N$ over a commutative semiring is generated additively by symbols $m\otimes n$. The defining relations give zero for a zero factor, distribute sums in either factor, and identify $(rm)\otimes n$ with $m\otimes(rn)$ for every scalar $r$.

## Idea

A map out can be specified first on pure tensors. The relations say exactly why separate linearity in the two vectors allows that prescription to extend to sums.

## Statements

- [Formal sums of bilinear generators](formal-sums-of-bilinear-generators.md) (`TensorProduct`)

## In Mathlib

- [The correspondence between semibilinear maps and semilinear maps from the tensor product (`TensorProduct.lift.equiv`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Basic.lean#L187 "TensorProduct.lift.equiv").
- [Applying one map to each factor (`TensorProduct.map`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Map.lean#L56 "TensorProduct.map").
- [Changing the parentheses of a threefold tensor product (`TensorProduct.assoc`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Associator.lean#L144 "TensorProduct.assoc").
