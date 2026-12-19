# Multilinear maps

Given a family of modules over a semiring and a target module, a multilinear map takes an indexed tuple to a target element. With all other positions fixed, it is additive and respects multiplication by a scalar in each position.

## Idea

For a bilinear example, changing one input at a time gives linear increments. Changing both simultaneously can also produce a mixed term.

## Statements

- [Linearity independently in each input position](linearity-independently-in-each-input-position.md) (`MultilinearMap`)

## In Mathlib

- [Testing equality of multilinear maps on tuples of basis vectors (`Module.Basis.ext_multilinear`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Multilinear/Basis.lean#L29 "Module.Basis.ext_multilinear").
- [Finite generation of the module of multilinear maps (`Module.Finite.multilinearMap`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Multilinear/FiniteDimensional.lean#L66 "Module.Finite.multilinearMap").
