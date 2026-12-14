# The affine isometry reflecting in a subspace

Let $P$ be an affine space modelled on a real or complex inner product space $V$, with its norm-induced metric. Let $S$ be a nonempty affine subspace with direction $U$. Assume every vector in $V$ splits as a sum of one in $U$ and one in $U^\perp$. Choose $a\in S$. For $p\in P$, decompose $p-a=u+w$ with $u\in U$ and $w\in U^\perp$. Reflection in $S$ is the bijective affine isometry $R_S:P\to P$ given by $R_S(p)=a+u-w$.

Source: Mathlib, [Projection, line 417](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Projection.lean#L417 "EuclideanGeometry.reflection").
