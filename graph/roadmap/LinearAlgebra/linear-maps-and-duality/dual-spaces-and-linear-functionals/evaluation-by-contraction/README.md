# Evaluation by contraction

For a module over a commutative semiring, left contraction sends the tensor of a linear functional $f$ and a vector $v$ to the scalar $f(v)$.

## Idea

The tensor product has made evaluation into a linear operation on one input. Linearity then specifies what happens to a sum of dual–vector tensors.

## Statements

- [Contracting a single dual–vector tensor](contracting-a-single-dual-vector-tensor.md)

## In Mathlib

- [`coevaluation_apply_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Coevaluation.lean#L48 "coevaluation_apply_one"): for a finite-dimensional vector space $V$ over a field $K$, the coevaluation map $K\to V\otimes V^\vee$ sends one to the sum of basis vectors tensored with their coordinate functionals.
- [`PiTensorProduct.dualDistrib`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/PiTensorProduct/Dual.lean#L43 "PiTensorProduct.dualDistrib"): for finitely many modules $M_i$, this linear map sends a tensor of functionals $f_i\in M_i^\vee$ to the functional on their tensor product whose value on a pure tensor of vectors $m_i$ is $\prod_i f_i(m_i)$.
