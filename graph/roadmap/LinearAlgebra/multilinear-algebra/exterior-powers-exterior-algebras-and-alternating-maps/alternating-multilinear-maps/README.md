# Alternating multilinear maps

For modules over a semiring and an index type $I$, an alternating map from $I$-indexed families of vectors in $M$ to $N$ is a multilinear map that vanishes whenever two distinct indices carry the same vector.

## Idea

This definition does not rely on division by two. Swapping arguments and changing sign cannot by itself enforce vanishing in characteristic two.

## Statements

- [Vanishing on a repeated argument](vanishing-on-a-repeated-argument.md) (`AlternatingMap`)

## In Mathlib

- [Holding the first argument apart from the remaining alternating arguments (`AlternatingMap.curryLeft`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Alternating/Curry.lean#L34 "AlternatingMap.curryLeft").
- [Antisymmetrizing an uncurried map with finite arity (`AlternatingMap.alternatizeUncurryFin`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Alternating/Uncurry/Fin.lean#L101 "AlternatingMap.alternatizeUncurryFin").
