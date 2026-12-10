# Half-spaces, quadrants and intervals

For a natural number $n\ge1$, the Euclidean half-space is the set $\{x\in\mathbb{R}^n:x_0\ge0\}$ inside the Euclidean space $\mathbb{R}^n$, whose coordinates are indexed $x_0,\dots,x_{n-1}$. It carries the subspace topology, and it is the model space for $n$-dimensional real manifolds with boundary.

## Idea

A manifold with boundary looks locally like a half-space rather than like all of $\mathbb{R}^n$. A manifold with corners looks locally like a quadrant $\{x:x_i\ge0\text{ for all }i\}$. To do calculus on such a region, one views it inside $\mathbb{R}^n$ through its inclusion, which is a model with corners. Derivatives at boundary points are then one-sided derivatives within the closed region.

The simplest example is a closed interval $[x,y]$ with $x < y$. One chart, $z\mapsto z-x$, works near the left end and another, $z\mapsto y-z$, near the right end; each identifies part of the interval with part of the half-line $[0,\infty)$. The change of charts $t\mapsto(y-x)-t$ is affine, so $[x,y]$ is a manifold with boundary of every smoothness class.

## Statements

- [The Euclidean half-space](euclidean-half-space.md) — the model space for manifolds with boundary.
- [The Euclidean quadrant](euclidean-quadrant.md) — the model space for manifolds with corners.
- [The half-space model with corners](half-space-model-with-corners.md) — how the half-space sits in $\mathbb{R}^n$ for calculus.
- [The quadrant model with corners](quadrant-model-with-corners.md) — the analogue for manifolds with corners.
- [A closed interval is a manifold with boundary](closed-interval-is-a-manifold-with-boundary.md) — the basic example of a manifold with boundary.
- [The boundary of a closed interval](boundary-of-a-closed-interval.md) — the two endpoints in this model.
- [A closed interval embeds smoothly in the real line](interval-inclusion-embedding.md)
- [Testing smoothness of maps into a closed interval](testing-maps-into-an-interval.md) — using inclusion into the line.
- [Testing smoothness of maps out of a closed interval](testing-maps-out-of-an-interval.md) — using projection from the line.

## Sources

Source: Mathlib, [the Euclidean half-space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Real.lean#L60 "EuclideanHalfSpace").

Source: Mathlib, [the interval embedding](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Icc.lean#L119 "isSmoothEmbedding_subtypeVal_Icc").
