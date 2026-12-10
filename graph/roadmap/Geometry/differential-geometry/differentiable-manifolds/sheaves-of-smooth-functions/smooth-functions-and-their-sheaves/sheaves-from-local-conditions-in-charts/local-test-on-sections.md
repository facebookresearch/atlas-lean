# A local test on functions in charts

Let $M$ and $N$ be topological spaces in the same universe, with charts in topological spaces $H$ and $K$, respectively. Fix structure groupoids on $H$ and $K$. Let $P(h,S,a)$ be a local condition on a map $h:H\to K$ at a point $a\in H$ relative to a set $S\subseteq H$. It is unchanged by shrinking $S$ around $a$, by changing $h$ away from $S\cup\{a\}$, and by the allowed changes of source or target coordinates wherever they apply.

A map $f:U\to N$ on an open subset of $M$ passes the lifted test if it is continuous and, for every $x\in U$, its expression in the preferred charts at $x$ and $f(x)$ satisfies $P$ at the coordinate of $x$ relative to all of $H$. This gives a local predicate on functions: it passes to restrictions, and a function on $U$ passes if each point of $U$ has an open neighbourhood in $U$ on which its restriction passes.

Source: Mathlib, [`StructureGroupoid.LocalInvariantProp.localPredicate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Basic.lean#L56 "StructureGroupoid.LocalInvariantProp.localPredicate").
