# Convex combinations of module-valued affine maps are weighted sums

Let $R$ and $S$ be partially ordered semirings. In each, $0<1$, adding the same element preserves and reflects order, and multiplication on the left or right by a positive element preserves strict inequalities. Let $X$ be an $R$-convex space. Let $M$ be an additive commutative monoid with left $R$- and $S$-module structures such that $s\cdot(r\cdot m)=r\cdot(s\cdot m)$ for every $s\in S$, $r\in R$ and $m\in M$. Suppose $M$ has both convex structures and, for each, convex combinations are the corresponding module-weighted sums.

Let $A$ be the space of maps $X\to M$ that preserve finite $R$-convex combinations. For every finitely supported weight function $w:A\to S$ with nonnegative values and sum one, the pointwise $S$-convex combination of the maps is the module sum $\sum_{f\in\operatorname{supp}(w)} w(f)\cdot f$ in $A$.

Source: Mathlib, [`Convexity.ConvexSpace.AffineMap.instIsModuleConvexSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/AffineMap/Module.lean#L106 "Convexity.ConvexSpace.AffineMap.instIsModuleConvexSpace").
