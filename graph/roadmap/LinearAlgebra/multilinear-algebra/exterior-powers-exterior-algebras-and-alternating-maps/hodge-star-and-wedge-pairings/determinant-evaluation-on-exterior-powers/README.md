# Determinant evaluation on exterior powers

For a module over a commutative ring, take $n$ linear functionals $f_j$ on it and $n$ vectors $v_i$. The exterior dual pairing of their two simple wedges is the determinant of the matrix with entry $f_j(v_i)$ in row $i$ and column $j$.

## Idea

Repeating a vector repeats a row and repeating a functional repeats a column. In either case the determinant vanishes, as required for an alternating construction on both sides.

## Statements

- [Pairing a wedge of functionals with a wedge of vectors](pairing-a-wedge-of-functionals-with-a-wedge-of-v.md) (`exteriorPower.pairingDual_ιMulti_ιMulti`)

## In Mathlib

- [The determinant formula induced by a bilinear form on the original module (`LinearMap.BilinForm.bilinForm_ιMulti_ιMulti`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/ExteriorPower/BilinForm.lean#L36 "LinearMap.BilinForm.bilinForm_ιMulti_ιMulti").
