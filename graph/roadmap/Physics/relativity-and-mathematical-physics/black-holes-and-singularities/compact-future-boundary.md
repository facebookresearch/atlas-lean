# Compactness of the future boundary in the Penrose argument

The compactness problem is to control the boundary $H=\partial J^+(S)$ of the causal
future of a closed trapped surface $S$ by a **single** affine interval. Work in the
$n$-dimensional globally hyperbolic spacetime of the [Penrose theorem](penrose-singularity-theorem.md),
with $n\ge 3$ and null convergence. Fix the smooth scales of the future null normals
at $S$, taking affine parameter zero there.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Global hyperbolicity in the causal hierarchy](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)
- [Null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence.md)
- [Null normal family and initial expansion](null-normal-geometry.md)
- [Chronological and causal futures](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)

## Proof depends on

- [Smooth variations of null normals](smooth-null-normal-variation.md)
- [Attainment of a maximum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Null generators of the boundary of the causal future](null-generators-of-the-future-boundary.md)
- [Focusing of null geodesic congruences](null-congruence-focusing.md)
- [Departure from the future boundary after a focal point](departure-after-a-focal-point.md)

## Expansion

1. Prove compactness of the space $B$ of normalized initial data over $S$ and
   continuity of the initial expansion on $B$. Use its maximum to choose $w>0$
   with both initial expansions strictly less than $-w$ everywhere.
2. Fix any such $w$ and put $L=(n-2)/w$. Under the contradiction hypothesis that
   each of these rays extends beyond $L$, construct the continuous evaluation map
   $F$ on $B\times[0,L]$ sending initial data and parameter to the geodesic point.
3. Prove the inclusion $H\subseteq F(B\times[0,L])$. Account for $H\cap S$ at
   parameter zero and use focusing and departure after a focal point to bound the
   other generators. Finish by proving compactness of $H$ as a closed subset of
   the compact image.

## Sources

- Curvature condition: ATLAS, `Lorentzian.Spacetime.NullConvergence`. Affine bound to use: [focusing of null geodesic congruences](null-congruence-focusing.md), part 2 and its focal point clause.
- Topological steps only: Mathlib, `IsCompact.exists_isMaxOn` in `Mathlib.Topology.Order.Compact`; `IsCompact.prod`, `IsCompact.image` and `IsCompact.of_isClosed_subset` in `Mathlib.Topology.Compactness.Compact`.
- Background for the bound: E. Witten, *Light rays, singularities, and all that*, Reviews of Modern Physics 92 (2020), 045004, arXiv:1901.03928v6, §5.4, equation (5.11), and §§5.5–5.6 (not read; unverified).
