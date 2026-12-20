# Absolutely convex sets and hulls

Suppose $R$ is a partially ordered seminormed ring acting by scalar multiplication on an additive commutative monoid $E$. A set $A\subseteq E$ is absolutely convex if both of the following hold: $a\cdot x\in A$ whenever $x\in A$ and $\lVert a\rVert\le1$; and $a\cdot x+b\cdot y\in A$ whenever $x,y\in A$ and $a,b\ge0$ satisfy $a+b=1$. In particular the empty set meets both requirements.

## Idea

Balance controls changes of scale of a single point; convexity lets two points be mixed. Intersecting sets with both properties retains both, which gives a way to form the smallest absolutely convex superset.

## Statements

- [Absolute convexity as balance and convexity (`AbsConvex`)](absolute-convexity-as-balance-and-convexity.md)

## In Mathlib

- [The hull obtained by imposing balance and convexity together](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/AbsConvex.lean#L80 "absConvexHull")
- [Bundled absolutely convex open sets containing zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/LocallyConvex/AbsConvexOpen.lean#L48 "AbsConvexOpenSets")
