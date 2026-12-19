# Evaluation by contraction

For a module over a commutative semiring, left contraction sends the tensor of a linear functional $f$ and a vector $v$ to the scalar $f(v)$.

## Idea

The tensor product has made evaluation into a linear operation on one input. Linearity then specifies what happens to a sum of dual–vector tensors.

## Statements

- [Contracting a single dual–vector tensor](contracting-a-single-dual-vector-tensor.md) (`contractLeft_apply`)

## In Mathlib

- [The dual construction sends one to a sum of basis and coordinate tensors (`coevaluation_apply_one`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Coevaluation.lean#L48 "coevaluation_apply_one").
- [Distributing coordinate functionals across an indexed tensor product (`PiTensorProduct.dualDistrib`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/PiTensorProduct/Dual.lean#L43 "PiTensorProduct.dualDistrib").
