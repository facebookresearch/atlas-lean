# A smooth scalar germ is a unit exactly when its value is nonzero

Let $k$ be a nontrivially normed field and $M$ a topological space in the same universe as $k$, with charts and a model with corners in a normed $k$-vector space. For any $x\in M$, let $\mathcal O_{M,x}$ be the ring of germs of smooth $k$-valued functions at $x$, and let $\operatorname{ev}_x:\mathcal O_{M,x}\to k$ be evaluation there. An element $a\in\mathcal O_{M,x}$ is a unit if and only if $a\notin\ker(\operatorname{ev}_x)$, that is, if and only if $\operatorname{ev}_x(a)\ne 0$.

Source: Mathlib, [`smoothSheafCommRing.isUnit_stalk_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/LocallyRingedSpace.lean#L58 "smoothSheafCommRing.isUnit_stalk_iff").
