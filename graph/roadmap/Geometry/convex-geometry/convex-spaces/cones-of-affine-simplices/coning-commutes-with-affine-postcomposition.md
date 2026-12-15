# Coning commutes with affine postcomposition

Let $R$ be a semiring with a partial order such that $0<1$, translation preserves and reflects order, and multiplication on either side by a positive element preserves strict inequalities. Let $Y,Z$ be $R$-convex spaces, $h:Y\to Z$ affine, and $s$ an affine simplex in $Y$ on $n+1$ vertices for an integer $n\ge0$. Write $C_y(s)$ for the affine simplex obtained by inserting $y\in Y$ as its first vertex. Then $C_{h(y)}(h\circ s)=h\circ C_y(s)$.

Source: Mathlib, [`Convexity.ConvexSpace.AffineMap.cone_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/AffineMapCone.lean#L71 "Convexity.ConvexSpace.AffineMap.cone_comp").
