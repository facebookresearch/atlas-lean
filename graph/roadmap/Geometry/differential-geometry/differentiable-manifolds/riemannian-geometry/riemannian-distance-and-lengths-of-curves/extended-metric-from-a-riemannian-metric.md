# Extended metric space defined by a Riemannian metric

Let $E$ be a real normed space, $I$ a model with corners on $E$ with model space $H$, and $M$ a $C^1$ manifold modelled on $I$ whose topology is $T_3$ (that is, $T_0$ and regular). Suppose each tangent space $T_xM$ carries an inner product compatible with its topology, and that these inner products depend continuously on $x$: they are given by a family of bilinear forms that is continuous as a section of the bundle of bilinear forms on the tangent bundle.

The extended metric space structure on $M$ defined by this Riemannian metric has as its extended distance the Riemannian extended distance $d(x,y)$, the infimum of $\int_0^1\lVert\gamma'(t)\rVert\,dt$ over continuous $C^1$ paths $\gamma:[0,1]\to M$ from $x$ to $y$ ($\infty$ when there is none), with the norms of the inner products. Its topology is the given topology of $M$, and its uniform structure is the one defined by $d$.

## Sources

- Mathlib, [`EMetricSpace.ofRiemannianMetric`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Riemannian/Basic.lean#L559 "EMetricSpace.ofRiemannianMetric").
