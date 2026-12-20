# Smooth partition of unity

Let $M$ be a space with an atlas modelled, through a model with corners $I$, on a real normed space $E$, and let $s\subseteq M$. A smooth partition of unity on $s$ is a family of $C^\infty$ functions $\rho_i:M\to\mathbb{R}$, indexed by any type, that are nonnegative, whose supports form a locally finite family, whose sum is $1$ at every point of $s$ and at most $1$ at every point of $M$. No finite-dimensionality, Hausdorff or $\sigma$-compactness assumption enters the definition.

## Idea

A partition of unity cuts the constant function $1$ into smooth pieces, each living on a small region. This is the standard way to pass from local to global: build an object in each chart, multiply by $\rho_i$, and add up. Because only finitely many $\rho_i$ are nonzero near each point, the sum is locally finite and keeps smoothness. Riemannian metrics, for instance, are glued together this way from the flat metrics of charts.

Allowing a set $s$ gives more flexibility: the functions add up to $1$ only on $s$, and to at most $1$ elsewhere. On a finite-dimensional, Hausdorff, $\sigma$-compact smooth manifold, partitions of unity subordinate to an open cover exist, and they give smooth functions separating two disjoint closed sets and smooth nonnegative functions with a prescribed open support.

## Statements

- [Smooth partition of unity on a set](smooth-partition-of-unity-on-a-set.md) — the definition.
- [Smooth separation of disjoint closed sets](smooth-separation-of-disjoint-closed-sets.md) — a smooth Urysohn function, one of the standard uses.
- [Open sets are supports of smooth functions](open-sets-are-supports-of-smooth-functions.md) — another consequence: every open set is exactly a smooth support.

## Sources

- Mathlib, [Mathlib/Geometry/Manifold/PartitionOfUnity.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/PartitionOfUnity.lean#L123 "SmoothPartitionOfUnity"), for the definition and these results.
