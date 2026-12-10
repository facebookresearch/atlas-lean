# The Lie group of invertible elements

Let $k$ be a nontrivially normed field and $A$ a complete normed unital $k$-algebra, not necessarily commutative. Write $A^\times$ for the group of elements of $A$ with a two-sided multiplicative inverse. Give it the chart that includes it into $A$, with $A$ as its own $k$-linear model space.

For every $r\in\mathbb N\cup\{\infty,\omega\}$, the group $A^\times$ is a $C^r$ manifold in this model, and the maps $(u,v)\mapsto uv$ and $u\mapsto u^{-1}$ are $C^r$. Here $r=\infty$ means smooth and $r=\omega$ means analytic.

Source: Mathlib, [the Lie group structure on the units](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/UnitsOfNormedAlgebra.lean#L64 "Units.instLieGroupModelWithCornersSelf").
