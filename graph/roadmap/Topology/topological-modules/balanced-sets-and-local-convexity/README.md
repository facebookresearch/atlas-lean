# Balanced sets and local convexity

Let $R$ be a seminormed ring with scalar multiplication on a set $E$. A subset $A$ of $E$ is balanced if for every $a\in R$ with $\lVert a\rVert\le1$ and every $x\in A$, the element $a\cdot x$ belongs to $A$. No topology on $E$ is required.

## Idea

Over the real numbers, the condition keeps the entire segment from $-x$ to $x$ whenever the set contains $x$. It does not mix two independently chosen points in the way convexity does.

## Statements

- [Sets stable under small scalars (`Balanced`)](sets-stable-under-small-scalars.md)

## In Mathlib

- [Closing a set under the balanced-set condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/BalancedCoreHull.lean#L78 "balancedHull")
- [Neighbourhood bases consisting of convex sets at every point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/LocallyConvex.lean#L50 "LocallyConvexSpace")
