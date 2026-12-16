# Triangle area after projective normalization

Let $u_j=(x_j,y_j,w_j)^\mathsf{T}\in\mathbb R^3$ for $j=1,2,3$, with $w_j>0$, and let $p_j=(x_j/w_j,y_j/w_j)$ in the plane. Write $M=[u_1\ u_2\ u_3]$ for the matrix with these columns. The unsigned area $A$, the absolute value of the oriented triangle area, satisfies

$$
A(p_1,p_2,p_3)=\frac{|\det M|}{2w_1w_2w_3}.
$$

In particular, if each $w_j\leq K$ and $|\det M|\geq\tau\geq 0$, then $A(p_1,p_2,p_3)\geq\tau/(2K^3)$.

## Expansion

Statement prerequisites:

- [Oriented triangle area](../convex-and-general-position-of-point-sets/oriented-triangle-area.md)

## Remarks

Dividing the $j$th column by $w_j$ gives the column $(x_j/w_j,y_j/w_j,1)^\mathsf{T}$. The determinant of the normalized matrix is $\det M$ times the product of the three reciprocals, by linearity in each column. Half the absolute determinant of this matrix gives the triangle area. The lower bound follows because the denominator is positive and at most $2K^3$.

## Sources

- The mathlib Community, [*mathlib4*, `Matrix.det_updateCol_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L429-L432), for scaling a determinant in one column.
- [Atlas, `orientedTriangleArea_eq_det`](https://github.com/facebookresearch/atlas-lean/blob/d87e011873a4372df7f55abb975e29a11306ac29/MathlibExt/Geometry/TwoD.lean#L201-L222), for the determinant formula with last row $(1,1,1)$.
