# Distance from an excentre to a touchpoint

Let $A_0,\ldots,A_n$ be the affinely independent vertices of an $n$-simplex, $n\ge 1$, in an affine space whose metric comes from a real inner product on its translation space. Write $h_i$ for the distance from $A_i$ to the affine span of the other vertices. For a subset $J$ of the vertex indices, put $u_i=-1/h_i$ if $i\in J$ and $u_i=1/h_i$ otherwise. Write $H=\sum_{i=0}^n u_i$. Suppose $H\ne 0$. For every $i$, the distance from the excentre for $J$ to its orthogonal projection onto the affine span of the vertices other than $A_i$ is the exradius for $J$.

Source: Mathlib, [Affine.Simplex.ExcenterExists.dist_excenter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/Basic.lean#L840 "Affine.Simplex.ExcenterExists.dist_excenter").
