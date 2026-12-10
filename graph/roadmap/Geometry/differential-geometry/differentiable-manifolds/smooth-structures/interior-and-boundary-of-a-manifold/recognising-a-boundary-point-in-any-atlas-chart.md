# Recognising a boundary point in any atlas chart

Let $M$ be a topological space with charts to a topological space $H$. Fix a model with corners $I:H\to E$, where $E$ is a normed vector space over a nontrivially normed field $k$. Assume that the atlas makes $M$ a $C^n$ manifold for this model, with $n$ a positive integer, $\infty$ (smooth), or $\omega$ (analytic).

Choose any chart $e:U\to V$ **in the given atlas**, and any point $x\in U$. Write $e_x$ for the chosen chart at $x$. Then $x$ is a boundary point, meaning that $I(e_x(x))$ lies in the frontier of $I(H)$ in $E$, if and only if $I(e(x))$ lies in the frontier of $I(V)$ in $E$. The latter set $I(V)$ is the target of the extended chart $I\circ e$.

Source: Mathlib, [`ModelWithCorners.isBoundaryPoint_iff_of_mem_atlas`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean#L310 "ModelWithCorners.isBoundaryPoint_iff_of_mem_atlas").
