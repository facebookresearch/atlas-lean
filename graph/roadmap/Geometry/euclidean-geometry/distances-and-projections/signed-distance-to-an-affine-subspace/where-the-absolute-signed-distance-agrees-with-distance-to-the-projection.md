# Where the absolute signed distance agrees with distance to the projection

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Let $S$ be a nonempty affine subspace with direction $U$. Assume each translation vector has a decomposition into a vector in $U$ and a vector in $U^\perp$. Write $\pi_S$ for orthogonal projection onto $S$. Fix $r\in P$ and write $D_{S,r}$ for signed distance from $S$ measured along the normal $r-\pi_S(r)$ (zero if that normal vanishes). For every $x$ in the affine span of $S\cup\{r\}$,

$$|D_{S,r}(x)|=d(x,\pi_S(x)).$$

Source: Mathlib, [SignedDist, line 273](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/SignedDist.lean#L273 "AffineSubspace.abs_signedInfDist_eq_dist_of_mem_affineSpan_insert").
