# Charted space

A charted space modelled on a topological space $H$ is a topological space $M$ equipped with a set of charts, its atlas, and with a preferred chart at each point. Each chart is an open partial homeomorphism from $M$ to $H$: a homeomorphism from an open subset of $M$ onto an open subset of $H$. The preferred chart at $x$ belongs to the atlas and its domain contains $x$. No compatibility between the charts is required, and the model space $H$ is part of the data.

## Idea

A charted space is the topological skeleton of a manifold: near every point, $M$ looks like an open piece of the model $H$. The model can be $\mathbb R^n$, a half-space for manifolds with boundary, or any other topological space. Smoothness is not part of the notion; it comes later, by restricting which changes of coordinates between charts are allowed (a structure groupoid).

Fixing a preferred chart at each point makes later definitions concrete. For instance, a map is smooth at $x$ when it is continuous at $x$ and smooth when read in the preferred charts at $x$ and at its image. Example: the circle $S^1\subset\mathbb R^2$ is charted over $\mathbb R$ by the two stereographic projections, from $(0,1)$ and from $(0,-1)$. One may choose the projection from $(0,1)$ at every point except $(0,1)$ itself, which gets the other projection.

## Statements

- [Charted space structure](charted-space-structure.md) — the definition: atlas, preferred charts and their two conditions.
- [Atlas of a charted space](atlas-of-a-charted-space.md) — the set of charts.
- [Preferred chart at a point](preferred-chart-at-a-point.md) — the chart chosen at each point.

## Sources

- Mathlib, [`ChartedSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ChartedSpace.lean#L141 "ChartedSpace").
