# The circumsphere pole determined by a choice of excentre

Let $A_0,\ldots,A_n$ be affinely independent points in an affine space whose metric comes from a real inner product on its translation space, with $n\ge 1$. Choose a vertex $A_i$ and a subset $J$ of the vertex indices. Let $E_J$ be the excentre for $J$: the signs of the reciprocal heights are negative on $J$ and positive elsewhere. If their signed sum vanishes, $E_J$ denotes the construction's default point instead.

Starting at $A_i$ on the circumsphere, take the direction $E_J-A_i$. The pole for $(J,i)$ is the second intersection with the sphere in this line direction. If the direction is zero or the line is tangent, the construction returns $A_i$.

Source: Mathlib, [Affine.Simplex.nsPole](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/SouthPole.lean#L52 "Affine.Simplex.nsPole").
