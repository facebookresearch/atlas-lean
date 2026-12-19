# The inclusion of the units of a complete normed algebra is smooth

Let $k$ be a nontrivially normed field and $A$ a complete normed unital $k$-algebra. Let $A^\times$ be its group of two-sided units. Use the charts induced by the open embedding of $A^\times$ into $A$ and the identity model on the normed space $A$ for both source and target. For every regularity order $n$ (a nonnegative integer, $\infty$ for smoothness, or $\omega$ for analyticity), the inclusion $A^\times\to A$ sending a unit to its underlying element is $C^n$. No finite-dimensionality is assumed.

## Idea

For real square matrices, the source consists of the invertible matrices and the map returns the matrix itself, not its inverse. In these coordinates the map is the identity restricted to an open set. The same coordinate description is what makes the inclusion transparent for a complete normed algebra.

Source: Mathlib, [`Units.contMDiff_val`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/UnitsOfNormedAlgebra.lean#L60 "Units.contMDiff_val").

## Statements

- [Regularity of the map taking a unit to its value](statement.md)
- [The unit chart returns the underlying ring element](the-unit-chart-returns-the-underlying-ring-eleme.md) — This identifies the coordinate map used in the inclusion theorem, before any scalar field is chosen.

## Background

- [Lie group](../../lie-theory/lie-groups/lie-group/README.md)

## In Mathlib

- [`Units.contMDiffSMul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/UnitsOfNormedAlgebra.lean#L86 "Units.contMDiffSMul") — Restricting a differentiable action of the algebra to its unit group preserves its regularity.
