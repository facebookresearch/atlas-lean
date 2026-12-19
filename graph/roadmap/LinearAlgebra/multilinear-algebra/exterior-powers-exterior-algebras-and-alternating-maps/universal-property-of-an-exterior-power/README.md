# Universal property of an exterior power

For modules $M,N$ over a commutative ring and a natural number $n$, the module of alternating $n$-argument maps from $M$ to $N$ is linearly equivalent to the module of linear maps from the $n$th exterior power of $M$ to $N$. The linear map corresponding to an alternating map evaluates on a simple wedge by applying that alternating map to its factors.

## Idea

The exterior power stores the alternating and multilinear relations once. A linear functional on it therefore need not separately check those relations every time it is evaluated.

## Statements

- [Linearizing alternating maps](linearizing-alternating-maps.md) (`exteriorPower.alternatingMapLinearEquiv`)

## In Mathlib

- [A basis of the exterior power formed from ordered wedges of basis elements (`Module.Basis.exteriorPower`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/ExteriorPower/Basis.lean#L95 "Module.Basis.exteriorPower").
