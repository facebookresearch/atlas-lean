# When two choices of signs give the same excentre

Let $A_0,\ldots,A_n$ be the affinely independent vertices of an $n$-simplex, $n\ge 1$, in an affine space whose metric comes from a real inner product on its translation space. Write $h_i$ for the distance from $A_i$ to the affine span of the other vertices. Let $J$ and $K$ be subsets of the vertex indices. For each $S\in\{J,K\}$, put $u_i(S)=-1/h_i$ if $i\in S$ and $u_i(S)=1/h_i$ otherwise. Write $H_S=\sum_{i=0}^n u_i(S)$. Suppose $H_J$ and $H_K$ are both nonzero. The excentre for $S$ is the point with barycentric coordinate $u_i(S)/H_S$ at each $A_i$. The excentres coincide if and only if $J=K$ or $J$ is the complement of $K$ in $\{0,\ldots,n\}$.

Source: Mathlib, [Affine.Simplex.ExcenterExists.excenter_eq_excenter_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/Basic.lean#L681 "Affine.Simplex.ExcenterExists.excenter_eq_excenter_iff").
