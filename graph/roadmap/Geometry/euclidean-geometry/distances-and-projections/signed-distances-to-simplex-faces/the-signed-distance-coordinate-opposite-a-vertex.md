# The signed-distance coordinate opposite a vertex

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Fix an integer $n\ge1$ and an $n$-simplex in $P$ with affinely independent vertices $p_0,\ldots,p_n$. For $0\le i\le n$, let $H_i$ be the affine span of the vertices other than $p_i$, and $h_i$ the orthogonal projection of $p_i$ onto $H_i$. The signed distance opposite $p_i$ is the continuous real affine map on all of $P$ given by signed distance from $H_i$ with reference point $p_i$. At $x\in P$ it measures the component of $x-h_i$ along the direction from $h_i$ to $p_i$.

Source: Mathlib, [SignedDist, line 298](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/SignedDist.lean#L298 "Affine.Simplex.signedInfDist").
