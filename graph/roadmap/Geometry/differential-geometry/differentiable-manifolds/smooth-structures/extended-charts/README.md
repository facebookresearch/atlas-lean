# Extended charts

Let $M$ be a topological space charted on a topological space $H$. Let $I:H\to E$ be a model with corners in a normed vector space $E$ over a nontrivially normed field $k$. If $e:U\to V$ is the chosen chart at $x\in M$, the extended chart at $x$ is the partial bijection $I\circ e:U\to I(V)$ with inverse $e^{-1}\circ I^{-1}$ on $I(V)$. No differentiability of the atlas is required to define it.

## Idea

The chart gives coordinates in $H$; the extended chart gives coordinates in the vector space where one takes derivatives. Its target need not be open in that vector space. Near the image of the base point, the target has exactly the shape of the model range.

## Statements

- [Extended chart at a point](extended-chart-at-a-point.md)
- [An extended chart target agrees locally with the model range](target-agrees-locally-with-model-range.md)
- [Regularity of a change of extended charts](regularity-of-a-change-of-extended-charts.md)

## Background

- [Model with corners](../model-with-corners/README.md)

## Sources

Source: Mathlib, [`extChartAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean#L436 "extChartAt").
