# Multiplication of two submodule tensors

For submodules $U,V$ of an algebra over a commutative semiring, the linear multiplication map on $U\otimes V$ sends a pure tensor $u\otimes v$ to the product $uv$ in the algebra, in that order.

## Idea

Even if neither submodule is closed under multiplication, the product still makes sense in the ambient algebra. This is why the target need not be either source submodule.

## Statements

- [Multiplying pure tensors in an ambient algebra](multiplying-pure-tensors-in-an-ambient-algebra.md) (`Submodule.mulMap_tmul`)

## In Mathlib

- [Multiplying tensors arising from subalgebras (`Subalgebra.mulMap`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Subalgebra.lean#L205 "Subalgebra.mulMap").
- [Sending a scalar tensor a vector to its multiple in an extended span (`Submodule.tensorToSpan_apply_tmul`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Span/TensorProduct.lean#L48 "Submodule.tensorToSpan_apply_tmul").
