# Squared distance from a weighted point to a fixed point

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Let $(p_i)_{i\in I}$ be a family of points of $P$ and let $J\subseteq I$ be finite. Let $A$ be the affine combination with real weights $w_i$ over $J$, where $\sum_{i\in J}w_i=1$. For every $q\in P$,

$$d(A,q)^2=\sum_{i\in J}w_i\,d(p_i,q)^2-\frac12\sum_{i\in J}\sum_{j\in J}w_iw_j\,d(p_i,p_j)^2.$$

Source: Mathlib, [Basic, line 88](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Basic.lean#L88 "EuclideanGeometry.dist_affineCombination_const_sq").
