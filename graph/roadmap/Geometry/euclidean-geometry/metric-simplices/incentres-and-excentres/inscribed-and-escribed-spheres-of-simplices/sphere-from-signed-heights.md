# The sphere determined by signed reciprocal heights

Let $A_0,\ldots,A_n$ be the affinely independent vertices of an $n$-simplex, $n\ge 1$, in an affine space whose metric comes from a real inner product on its translation space. Write $h_i$ for the distance from $A_i$ to the affine span of the other vertices. For a subset $J$ of the vertex indices, put $u_i=-1/h_i$ if $i\in J$ and $u_i=1/h_i$ otherwise. Write $H=\sum_{i=0}^n u_i$.

When $H\ne 0$, the sphere for $J$ has as its centre the point with barycentric coordinates $u_i/H$ and as its radius $1/|H|$. When $H=0$, the construction returns a sphere of radius zero centred at a fixed default point; it does not specify a geometric excentre.

Source: Mathlib, [Affine.Simplex.exsphere](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/Basic.lean#L346 "Affine.Simplex.exsphere").
