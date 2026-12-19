# Invariant bilinear forms on root systems

An invariant form for a root pairing is a symmetric bilinear form on its weight module such that each root has nonzero self-pairing under the form and every root reflection preserves the form when applied to both arguments.

## Idea

Over the reals, a mirror reflection preserves dot products without fixing each vector. In particular the normal vector reverses sign, but its squared length is unchanged.

## Statements

- [Reflection invariance of a bilinear form](reflection-invariance-of-a-bilinear-form.md) (`RootPairing.InvariantForm`)

## In Mathlib

- [`RootPairing.RootForm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/RootSystem/Finite/CanonicalBilinear.lean#L84 "RootPairing.RootForm"): the canonical bilinear form on weights.
- [`RootPairing.rootForm_nondegenerate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/RootSystem/Finite/Nondegenerate.lean#L261 "RootPairing.rootForm_nondegenerate"): the canonical root form is nondegenerate for an anisotropic root system with finite index set over an integral domain.
