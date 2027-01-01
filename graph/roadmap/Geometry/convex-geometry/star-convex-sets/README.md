# Star-convex sets

Let $R$ be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities, $X$ an abstract convex space over $R$, and $x\in X$. A subset $S\subseteq X$ is star-convex at $x$ when for every $y\in S$ and every pair $a,b\ge0$ in $R$ with $a+b=1$, the combination with weight $a$ at $x$ and $b$ at $y$ belongs to $S$. There is no separate assumption that $x\in S$.

## Idea

Unlike convexity, only segments starting at one chosen centre are tested. The empty set satisfies the condition vacuously. If the set is nonempty, taking full weight at the centre puts the centre in the set.

## Statements

- [Closed segments from a designated centre (`Convexity.IsStarConvexSet`)](closed-segments-from-a-designated-centre.md)
- [The centre belongs to a nonempty star-convex set (`Convexity.IsStarConvexSet.mem`)](centre-of-a-nonempty-set.md)
- [Each point of a convex set is a star centre (`Convexity.IsConvexSet.isStarConvexSet`)](star-convexity-of-a-convex-set.md)
- [A union of star-convex sets with a common centre (`Convexity.IsStarConvexSet.sUnion`)](union-with-a-common-centre.md)

## Background

- [Convex sets in convex spaces](../convex-sets-in-convex-spaces/README.md)

## In Mathlib

- [The empty set is star-convex at every point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Star.lean#L52 "Convexity.IsStarConvexSet.empty")
