# The circumsphere pole determined by a choice of excentre

Let $A_0,\ldots,A_n$ be affinely independent points in an affine space whose metric comes from a real inner product on its translation space, with $n\ge 1$. Choose a vertex $A_i$ and a subset $J$ of the vertex indices. At each vertex $A_k$, let $u_k$ be the reciprocal of its height above the opposite facet span, taken with a minus sign if $k\in J$ and a plus sign otherwise. Put $H=\sum_{k=0}^n u_k$. If $H\ne 0$, the excentre $E_J$ has barycentric coordinate $u_k/H$ at each $A_k$. If $H=0$, $E_J$ denotes the construction's default point instead.

Starting at $A_i$ on the circumsphere, take the direction $E_J-A_i$. The pole for $(J,i)$ is the second intersection with the sphere in this line direction. If the direction is zero or the line is tangent, the construction returns $A_i$.

Source: Mathlib, [Affine.Simplex.nsPole](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/SouthPole.lean#L52 "Affine.Simplex.nsPole").
