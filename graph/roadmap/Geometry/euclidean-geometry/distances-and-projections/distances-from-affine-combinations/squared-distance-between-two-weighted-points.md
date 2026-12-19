# Squared distance between two weighted points

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Let $(p_i)_{i\in I}$ be a family of points of $P$ and let $J\subseteq I$ be finite. Let $a_i,b_i$ be real weights with $\sum_{i\in J}a_i=\sum_{i\in J}b_i=1$. Write $A,B$ for the affine combinations of the $p_i$ over $J$ with these respective weights, and put $c_i=a_i-b_i$. Then

$$d(A,B)^2=-\frac12\sum_{i\in J}\sum_{j\in J}c_i c_j\,d(p_i,p_j)^2.$$

Source: Mathlib, [Basic, line 74](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Basic.lean#L74 "EuclideanGeometry.dist_affineCombination").
