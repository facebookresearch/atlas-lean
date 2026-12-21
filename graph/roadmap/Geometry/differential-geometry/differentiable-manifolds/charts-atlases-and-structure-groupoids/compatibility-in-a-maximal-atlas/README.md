# Compatibility in a maximal atlas

Let $M$ be a topological space charted on a topological space $H$, and let $G$ be a structure groupoid of allowed changes of coordinates on $H$. A chart is in the maximal atlas for $G$ when its transitions in both directions with every chart of the given atlas belong to $G$.

If $e$ and $d$ are both in this maximal atlas, then $d\circ e^{-1}$ belongs to $G$, as an open partial homeomorphism on its transition domain.

## Idea

Membership in the maximal atlas tests a chart against the original atlas. The conclusion compares two charts that passed that test.

## Statements

- [Transitions between maximal-atlas charts](transitions-between-maximal-atlas-charts.md)
- [The original atlas lies in the maximal atlas](the-original-atlas-lies-in-the-maximal-atlas.md)

## Background

- [Structure groupoid](../structure-groupoid/README.md)
- [Charted space](../charted-space/README.md)

## Sources

- Mathlib, [`StructureGroupoid.compatible_of_mem_maximalAtlas`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/HasGroupoid.lean#L122 "StructureGroupoid.compatible_of_mem_maximalAtlas").
