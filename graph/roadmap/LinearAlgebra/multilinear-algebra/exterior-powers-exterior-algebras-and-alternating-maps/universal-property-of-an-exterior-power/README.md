# Universal property of an exterior power

For modules $M,N$ over a commutative ring and a natural number $n$, the module of alternating $n$-argument maps from $M$ to $N$ is linearly equivalent to the module of linear maps from the $n$th exterior power of $M$ to $N$.

## Idea

The exterior power stores the alternating and multilinear relations once. A linear functional on it therefore need not separately check those relations every time it is evaluated.

## Statements

- [Linearizing alternating maps](linearizing-alternating-maps.md) (`exteriorPower.alternatingMapLinearEquiv`)

## In Mathlib

- [`Module.Basis.exteriorPower`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/ExteriorPower/Basis.lean#L95 "Module.Basis.exteriorPower"): a basis of the exterior power formed from ordered wedges of basis elements.
- [`exteriorPower.alternatingMapLinearEquiv_apply_ιMulti`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/ExteriorPower/Basic.lean#L227 "exteriorPower.alternatingMapLinearEquiv_apply_ιMulti"): evaluating the induced linear map on a simple wedge applies the alternating map to its factors.
