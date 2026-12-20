# Smoothness of atlas charts

Let $M$ be a topological space charted on a topological space $H$. Fix a model with corners $I:H\to E$ into a normed vector space over a nontrivially normed field $k$. Let $n$ be a nonnegative integer, $\infty$ (smooth regularity) or $\omega$ (analytic regularity). The maximal $C^n$ atlas consists of open partial homeomorphisms compatible with every original chart: both transition functions must be $C^n$ on their transition domains when read through $I$ in its range.

Suppose the original atlas makes $M$ a $C^n$ manifold for $I$. For an open partial homeomorphism $e:U\to V$ from $M$ to $H$, membership in the maximal $C^n$ atlas is equivalent to the conjunction of two conditions: $e$ is $C^n$ on $U$, and $e^{-1}$ is $C^n$ on $V$. Both use the model $I$, with $H$ charted on itself.

## Idea

The criterion tests both directions on the open sets where the partial homeomorphism and its inverse are charts.
On a $C^n$ manifold, each preferred chart belongs to the maximal atlas, so the forward part of the criterion gives its $C^n$ regularity on its domain.

## Statements

- [A two-sided regularity test for maximal-atlas membership](a-two-sided-regularity-test-for-maximal-atlas-me.md)
- [The inverse of a maximal-atlas chart is regular on its target](the-inverse-of-a-maximal-atlas-chart-is-regular.md)

## Background

- [Smooth map between manifolds](../smooth-map-between-manifolds/README.md)

## In Mathlib

- [Local structure-preserving maps in the differentiability groupoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Atlas.lean#L263 "isLocalStructomorphOn_contDiffGroupoid_iff")

## Sources

- Mathlib, [`IsManifold.mem_maximalAtlas_iff_contMDiffOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Atlas.lean#L203 "IsManifold.mem_maximalAtlas_iff_contMDiffOn").
