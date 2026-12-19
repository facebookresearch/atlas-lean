# Ceva's product identity

Take an affine triangle with vertices $A_i$, indexed cyclically modulo three, over a commutative ring without zero divisors. For each $i$ choose a scalar $r_i$ and mark the point $A_{i+1}+r_i(A_{i+2}-A_{i+1})$. If the three lines from $A_i$ to their respective marked points have a common point, then $\prod_i r_i=\prod_i(1-r_i)$.

Source: Mathlib, [`Affine.Triangle.prod_eq_prod_one_sub_of_mem_line_point_lineMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/Ceva.lean#L134 "Affine.Triangle.prod_eq_prod_one_sub_of_mem_line_point_lineMap").
