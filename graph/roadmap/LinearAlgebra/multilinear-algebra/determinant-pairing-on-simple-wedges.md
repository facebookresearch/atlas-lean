# The determinant pairing on simple wedges

Let $R$ be a commutative ring, $M$ an $R$-module and $B$ an $R$-bilinear form on $M$. For each natural number $r$ let $B_r$ be the induced bilinear form on $\bigwedge^r M$. Given two $r$-tuples $u$ and $w$ in $M$,

$$
 B_r(u_1\wedge\cdots\wedge u_r,\;w_1\wedge\cdots\wedge w_r)
   =\det\bigl(B(u_j,w_i)\bigr)_{i,j=1}^r.
$$

This uses neither a basis of $M$ nor a symmetry assumption on $B$. For $r=0$ both wedges are the unit and the empty determinant is $1$.

## Sources

- Mathlib, [bilinear forms on exterior powers, determinant formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/ExteriorPower/BilinForm.lean#L36 "LinearMap.BilinForm.bilinForm_ιMulti_ιMulti").
