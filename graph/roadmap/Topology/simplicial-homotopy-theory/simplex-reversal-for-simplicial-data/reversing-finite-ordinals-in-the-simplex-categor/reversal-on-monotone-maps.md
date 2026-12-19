# Reversal on monotone maps

Write $[n]=\{0,\ldots,n\}$ with its usual order. The reversal functor of the simplex category fixes each object $[n]$ and sends a monotone map $f:[n]\to[m]$ to the map $i\mapsto m-f(n-i)$. It is covariant: the new map has the same source and target as $f$.

## Sources

Source: Mathlib, [`SimplexCategory.rev`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplexCategory/Rev.lean#L33 "SimplexCategory.rev").
