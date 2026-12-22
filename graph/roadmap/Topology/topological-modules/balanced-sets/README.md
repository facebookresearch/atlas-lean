# Balanced sets

Let $R$ be a seminormed ring with scalar multiplication on a set $E$. A subset $A$ of $E$ is balanced if for every $a\in R$ with $\lVert a\rVert\le1$ and every $x\in A$, the element $a\cdot x$ belongs to $A$. The empty set is balanced. No topology on $E$ is required.

## Idea

In a real vector space, a balanced set containing $x$ contains the entire segment from $-x$ to $x$. It does not mix two independently chosen points in the way convexity does.

## Statements

- [Sets stable under small scalars (`Balanced`)](sets-stable-under-small-scalars.md)

## In Mathlib

- [Closing a set under the balanced-set condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/BalancedCoreHull.lean#L78 "balancedHull")
