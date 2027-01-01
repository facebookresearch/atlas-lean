# Testing the maximal product on elementary dual tensors

Let $R$ be a linearly ordered commutative ring with $0<1$ in which addition preserves strict inequalities and multiplication by a positive scalar does likewise. Let $C\subseteq G$ and $D\subseteq H$ be pointed cones in $R$-modules: they contain zero and are closed under addition and scaling by nonnegative elements of $R$. A tensor $z\in G\otimes_R H$ belongs to the maximal tensor product (the dual of the minimal product of the two dual cones) if and only if $(f\otimes g)(z)\geq 0$ for every $R$-linear functional $f:G\to R$ nonnegative on $C$ and every $R$-linear functional $g:H\to R$ nonnegative on $D$. The functional $f\otimes g$ here takes $x\otimes y$ to $f(x)g(y)$ and extends linearly.

Source: Mathlib, [`PointedCone.mem_maxTensorProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/TensorProduct.lean#L71 "PointedCone.mem_maxTensorProduct").
