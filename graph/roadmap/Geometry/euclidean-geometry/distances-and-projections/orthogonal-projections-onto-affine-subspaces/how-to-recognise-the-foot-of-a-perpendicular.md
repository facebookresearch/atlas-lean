# How to recognise the foot of a perpendicular

Let $P$ be an affine space modelled on a real or complex inner product space $V$, with its norm-induced metric. Let $S$ be a nonempty affine subspace with direction $U$. Assume every vector in $V$ splits as a sum of one in $U$ and one in $U^\perp$. Write $\pi_S$ for orthogonal projection onto $S$. For any $p,q\in P$,

$$\pi_S(p)=q\quad\Longleftrightarrow\quad q\in S\ \text{and}\ p-q\in U^\perp.$$

Source: Mathlib, [Projection, line 220](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Projection.lean#L220 "EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem").
