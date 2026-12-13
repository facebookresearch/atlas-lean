# Characterising the point of tangency on a facet span

Let $A_0,\ldots,A_n$ be the affinely independent vertices of an $n$-simplex, $n\ge 1$, in an affine space whose metric comes from a real inner product on its translation space. Write $h_i$ for the distance from $A_i$ to the affine span of the other vertices. For a subset $J$ of the vertex indices, put $u_i=-1/h_i$ if $i\in J$ and $u_i=1/h_i$ otherwise. Write $H=\sum_{i=0}^n u_i$. Suppose $H\ne 0$. The excentre $E$ for $J$ has barycentric coordinate $u_k/H$ at each vertex $A_k$. Choose any index $i$ and any point $p$ of the ambient space. Write $F_i$ for the affine span of all the vertices except $A_i$.

The sphere for $J$, with centre $E$ and radius $1/|H|$, is tangent to $F_i$ at $p$ if and only if $p$ is the orthogonal projection of $E$ onto $F_i$. Here tangency at $p$ means that $p$ belongs to both the sphere and $F_i$ and that the radius vector $p-E$ is orthogonal to every direction in $F_i$.

Source: Mathlib, [Affine.Simplex.ExcenterExists.isTangentAt_exsphere_iff_eq_touchpoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/Basic.lean#L900 "Affine.Simplex.ExcenterExists.isTangentAt_exsphere_iff_eq_touchpoint").
