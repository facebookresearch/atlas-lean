# Universal property of indexed tensor products

For a family of modules over a commutative semiring, multilinear maps from the family into a module $E$ form a module linearly equivalent to the linear maps from its indexed tensor product into $E$. The correspondence sends a pure tensor to the value of the original multilinear map on its factors.

## Idea

A pure tensor takes one entry from every factor. Requiring multilinearity before passing to the tensor product makes its value independent of the chosen expansion.

## Statements

- [Linearizing maps of a family of modules](linearizing-maps-of-a-family-of-modules.md) (`PiTensorProduct.lift`)

## In Mathlib

- [Coordinates from bases in the individual factors (`Module.Basis.piTensorProduct`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/PiTensorProduct/Basis.lean#L36 "Module.Basis.piTensorProduct").
- [Finite generation for a finite family of finitely generated factors (`PiTensorProduct.finite`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/PiTensorProduct/Finite.lean#L26 "PiTensorProduct.finite").
- [Spanning the product by tensors of generators (`PiTensorProduct.submodule_span_eq_top`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/PiTensorProduct/Generators.lean#L129 "PiTensorProduct.submodule_span_eq_top").
- [Combining multilinear maps on disjoint families of arguments using a tensor product (`MultilinearMap.domCoprodDep`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Multilinear/TensorProduct.lean#L42 "MultilinearMap.domCoprodDep").
