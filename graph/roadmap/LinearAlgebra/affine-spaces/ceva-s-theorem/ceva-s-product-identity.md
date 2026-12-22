# Ceva's product identity

Let $A_0,A_1,A_2$ be affinely independent points of an affine space over a commutative ring without zero divisors. Read the indices modulo three. For each $i$ choose a scalar $r_i$ and mark the point $B_i=A_{i+1}+r_i(A_{i+2}-A_{i+1})$. If one point belongs to all three lines, where the $i$th line is the affine span of $A_i$ and $B_i$ over the given ring, then $\prod_i r_i=\prod_i(1-r_i)$.

Source: Mathlib, [`Affine.Triangle.prod_eq_prod_one_sub_of_mem_line_point_lineMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/Ceva.lean#L134 "Affine.Triangle.prod_eq_prod_one_sub_of_mem_line_point_lineMap").
