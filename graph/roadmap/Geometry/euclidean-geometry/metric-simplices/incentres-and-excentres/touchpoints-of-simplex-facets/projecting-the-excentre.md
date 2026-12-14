# Projecting the excentre onto a facet span

Let $A_0,\ldots,A_n$ be the affinely independent vertices of an $n$-simplex, $n\ge 1$, in an affine space whose metric comes from a real inner product on its translation space. Choose a set $J$ of vertex indices and a vertex $A_i$. For each $k$, let $u_k$ be the reciprocal of the distance from $A_k$ to the affine span of the other vertices, taken with a minus sign if $k\in J$ and a plus sign otherwise. Write $H=\sum_{k=0}^n u_k$. If $H\ne 0$, the excentre $E_J$ has barycentric coordinate $u_k/H$ at each $A_k$. If $H=0$, the construction uses a default point for $E_J$. The touchpoint for $J$ opposite $A_i$ is the orthogonal projection of $E_J$ onto the affine span of the other vertices. The empty set selects the incentre.

Source: Mathlib, [Affine.Simplex.touchpoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/Basic.lean#L779 "Affine.Simplex.touchpoint").
