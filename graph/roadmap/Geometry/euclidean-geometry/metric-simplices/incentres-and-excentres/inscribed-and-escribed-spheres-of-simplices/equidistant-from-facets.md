# Excentres are exactly the points equidistant from the facet spans

Let $A_0,\ldots,A_n$ be the affinely independent vertices of an $n$-simplex, $n\ge 1$, in an affine space whose metric comes from a real inner product on its translation space. For each $i$, let $F_i$ be the affine span of all vertices except $A_i$, and let $h_i$ be the distance from $A_i$ to $F_i$. Fix a point $p$ in the affine span of the whole simplex.

There is a real number $r$ such that, for every $i$, the distance from $p$ to its orthogonal projection on $F_i$ is $r$, if and only if there is a subset $J$ of the vertex indices for which the signed sum of the $1/h_i$ (negative on $J$, positive elsewhere) is nonzero and $p$ is the corresponding excentre. The empty subset is allowed.

Source: Mathlib, [Affine.Simplex.exists_forall_dist_eq_iff_exists_excenterExists_and_eq_excenter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/Basic.lean#L967 "Affine.Simplex.exists_forall_dist_eq_iff_exists_excenterExists_and_eq_excenter").
