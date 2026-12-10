# Sheaves from local conditions in charts

Let $M$ and $N$ be topological spaces in the same universe, with charts in topological spaces $H$ and $K$, respectively. Fix structure groupoids on $H$ and $K$. Let $P(h,S,a)$ be a local condition on a map $h:H\to K$ at a point $a\in H$ relative to a set $S\subseteq H$. It is unchanged by shrinking $S$ around $a$, by changing $h$ away from $S\cup\{a\}$, and by the allowed changes of source or target coordinates wherever they apply.

There is a sheaf on $M$ whose sections over an open set $U$ are the continuous maps $U\to N$ that pass $P$ in the preferred charts at every point (tested relative to all of $H$).

## Idea

To glue maps, first glue their values. The condition in charts need only be checked near each point, so it can be checked on a member of the cover.

## Statements

- [The sheaf of maps satisfying a chart condition](sheaf-of-maps-satisfying-a-chart-condition.md)
- [A local test on functions in charts](local-test-on-sections.md)

## Background

- [Structure groupoid](../../../charts-atlases-and-structure-groupoids/structure-groupoid/README.md)

## In Mathlib

- [Every section satisfies the lifted condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Basic.lean#L87 "StructureGroupoid.LocalInvariantProp.section_spec").
