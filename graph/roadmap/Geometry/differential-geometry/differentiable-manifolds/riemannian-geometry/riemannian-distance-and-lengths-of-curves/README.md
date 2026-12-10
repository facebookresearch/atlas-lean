# Riemannian manifolds: distance as infimum of path lengths

Let $M$ be a space with charts modelled by a model with corners $I$ on a real normed space, whose tangent spaces carry an inner product (more generally, an extended norm). The length of a curve is the integral of the norm of its velocity, and the Riemannian distance $d(x,y)\in[0,\infty]$ is the infimum of the lengths of $C^1$ paths $[0,1]\to M$ from $x$ to $y$, equal to $\infty$ when there is none. A space with charts, an extended distance (not required to induce the given topology) and inner products on its tangent spaces is a Riemannian manifold in this sense when its distance is this Riemannian distance; on a $C^1$ manifold whose topology is $T_0$ and regular and whose inner products depend continuously on the point, the Riemannian distance defines an extended metric space structure with the original topology.

## Idea

A Riemannian metric measures the length of tangent vectors, hence the speed of a moving point, and integrating speed gives the length of a path. The distance between two points is then the length of the shortest way from one to the other, or the infimum if no shortest path exists. In a Euclidean space with its standard inner product, the straight segment is shortest and the distance is the usual one, $\lVert x-y\rVert$; on the round sphere it is the length of the shorter great-circle arc.

The distance is extended, with values in $[0,\infty]$, because points in different connected components cannot be joined by any path. Recovering the original topology from this distance needs some work: near each point the inner products are comparable to a fixed norm in a chart, which bounds lengths above and below.

## Statements

- [Riemannian manifold (distance equal to path length)](riemannian-manifold.md) — the main notion: the given distance is the infimum of path lengths.
- [Length of a path in a manifold](length-of-a-path-in-a-manifold.md) — the length of a curve, the integrand of the distance.
- [Riemannian extended distance](riemannian-extended-distance.md) — the infimum of lengths of $C^1$ paths.
- [Extended metric space defined by a Riemannian metric](extended-metric-from-a-riemannian-metric.md) — the Riemannian distance as an extended metric with the original topology.

## Sources

- Mathlib, [`Mathlib/Geometry/Manifold/Riemannian/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Riemannian/Basic.lean#L80 "IsRiemannianManifold").
- Mathlib, [`Mathlib/Geometry/Manifold/Riemannian/PathELength.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Riemannian/PathELength.lean#L208 "Manifold.riemannianEDist").
