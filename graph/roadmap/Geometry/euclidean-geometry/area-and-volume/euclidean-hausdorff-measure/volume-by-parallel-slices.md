# Volume as an integral of parallel slices

Let $P$ be an affine space over a finite-dimensional real inner product space $V$, with distance given by the norm in $V$, and equip both spaces with their Borel $\sigma$-algebras. Write $d=\dim V$ and $\mu^k$ for $k$-dimensional Euclidean Hausdorff measure on $P$. Fix a point $p\in P$ and a nonzero vector $v\in V$. For every measurable set $A\subseteq P$,

$$
\mu^d(A)=\lVert v\rVert\int_{\mathbb R}\mu^{d-1}\bigl(A\cap(p+tv+v^\perp)\bigr)\,dt.
$$

Here $p+tv+v^\perp$ is the affine subspace through $p+tv$ whose direction is the orthogonal complement of the span of $v$, and the integral is the nonnegative, possibly infinite, Lebesgue integral.

Source: Mathlib, [EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Volume/Measure.lean#L332 "EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral").
