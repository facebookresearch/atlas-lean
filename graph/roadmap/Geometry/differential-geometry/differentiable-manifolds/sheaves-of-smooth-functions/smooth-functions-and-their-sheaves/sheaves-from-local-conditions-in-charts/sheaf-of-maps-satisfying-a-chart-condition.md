# The sheaf of maps satisfying a chart condition

Let $M$ and $N$ be topological spaces in the same universe, with charts in topological spaces $H$ and $K$, respectively. Fix structure groupoids on $H$ and $K$. Let $P(h,S,a)$ be a local condition on a map $h:H\to K$ at a point $a\in H$ relative to a set $S\subseteq H$. It is unchanged by shrinking $S$ around $a$, by changing $h$ away from $S\cup\{a\}$, and by the allowed changes of source or target coordinates wherever they apply.

A map $f:U\to N$ on an open subset of $M$ passes the lifted test if it is continuous and, for every $x\in U$, its expression in the preferred charts at $x$ and $f(x)$ satisfies $P$ at the coordinate of $x$ relative to all of $H$. Assign to each open $U\subseteq M$ the set of maps passing this test, and to each inclusion of opens the restriction of maps. This defines a sheaf of sets on $M$.

Source: Mathlib, [`StructureGroupoid.LocalInvariantProp.sheaf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Basic.lean#L79 "StructureGroupoid.LocalInvariantProp.sheaf").
