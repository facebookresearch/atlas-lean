# The sheaf defined by a local condition in preferred charts

Let $M,N$ be topological spaces in the same universe with charts in topological spaces $H,K$, respectively. Fix structure groupoids on $H,K$ specifying allowed coordinate changes. Let $P(q,S,a)$ be a condition on a map $q:H\to K$, a subset $S\subseteq H$ and a point $a\in H$. Assume it is local at $a$, respects agreement on $S$ and at $a$, and is invariant under the allowed changes of source and target coordinates wherever applicable. This defines a sheaf of sets on $M$. Its sections over an open $U$ are continuous maps $f:U\to N$ for which, at each $x\in U$, the expression of $f$ in the preferred charts at $x,f(x)$ satisfies $P$ at the coordinate of $x$ relative to all of $H$. Restriction is ordinary restriction of functions.

## Idea

Given sections on an open cover that agree on overlaps, the value at a point can be taken from any patch containing it. This glues their underlying functions uniquely. The extra condition causes no further choice: continuity and the chart test can each be checked near the point on that same patch.

Source: Mathlib, [`StructureGroupoid.LocalInvariantProp.sheaf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Basic.lean#L79 "StructureGroupoid.LocalInvariantProp.sheaf").

## Statements

- [Functions satisfying a lifted chart condition form a sheaf](statement.md)

## Background

- [Chart-invariant local properties](../../charts-atlases-and-structure-groupoids/chart-invariant-local-properties/README.md)

## In Mathlib

- [`StructureGroupoid.LocalInvariantProp.localPredicate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Basic.lean#L56 "StructureGroupoid.LocalInvariantProp.localPredicate") — This packages the chart condition with the restriction and locality rules used to form the sheaf.
