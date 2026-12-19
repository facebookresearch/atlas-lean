# Midpoints

In an affine space over a ring in which two is invertible, the midpoint of $x$ and $y$ is the value of the affine line from $x$ to $y$ at the inverse of two: translate $x$ by $2^{-1}(y-x)$.

## Idea

The construction halves a displacement, not a point. It therefore does not depend on a choice of origin.

## Statements

- [Halfway along an affine line](halfway-along-an-affine-line.md) (`midpoint`)

## In Mathlib

- [The line parameter for the midpoint over a characteristic-zero division ring (`lineMap_inv_two`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/MidpointZero.lean#L29 "lineMap_inv_two").
