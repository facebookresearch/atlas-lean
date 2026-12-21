# Regularity of a change of extended charts

Let $M$ be a topological space charted on a topological space $H$. Fix a model with corners $I:H\to E$ in a normed vector space $E$ over a nontrivially normed field $k$. The regularity $n$ may be a nonnegative integer, $\infty$ (smooth), or $\omega$ (analytic).

Let $e:U\to H$ and $f:V\to H$ be charts in the maximal $C^n$ atlas for $I$: each is a homeomorphism onto an open subset of $H$ and is $C^n$-compatible with every chart of the given atlas. Compatibility means that changes of coordinates, expressed through $I$, are $C^n$ on their domains in both directions. For $W=U\cap V$, the change from the extended $e$-coordinates to the extended $f$-coordinates,

$$
I(e(p))\longmapsto I(f(p)),\qquad p\in W,
$$

is $C^n$ over $k$ on its domain $I(e(W))$. The hypothesis concerns the two charts; it does not require that the given atlas already make $M$ a $C^n$ manifold.

Source: Mathlib, [`ModelWithCorners.contDiffOn_extendCoordChange`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean#L378 "ModelWithCorners.contDiffOn_extendCoordChange").
