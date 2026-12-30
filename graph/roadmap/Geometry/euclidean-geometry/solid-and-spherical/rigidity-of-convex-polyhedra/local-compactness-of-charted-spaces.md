# Local compactness of charted spaces

Let $H$ and $X$ be topological spaces. Suppose $X$ has an [atlas of charts](../../../differential-geometry/differentiable-manifolds/charts-atlases-and-structure-groupoids/charted-space/charted-space-structure.md) modeled on $H$: at each point there is a chosen chart taking an open neighborhood of that point homeomorphically onto an open subset of $H$.

If $H$ is locally compact, then $X$ is locally compact. Here local compactness means that every neighborhood of every point contains a [compact neighborhood](../../../../Topology/compactness/compact-neighbourhood-bases/fitting-a-compact-neighbourhood-inside-a-given-o.md) of that point. No separation or countability assumption is required.

## Sources

- Mathlib, [`ChartedSpace.locallyCompactSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ChartedSpace.lean#L244 "ChartedSpace.locallyCompactSpace").
