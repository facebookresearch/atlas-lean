# One-point compactification

Let $X$ be any topological space and write $X^+=X\cup\{\infty\}$ for its one-point compactification, with $\infty$ a new point. A subset $U$ of $X^+$ is open if and only if $U\cap X$ is open in $X$ and, whenever $\infty\in U$, the complement $X\setminus U$ is compact. No separation or local compactness assumption is needed for this description. In particular, the singleton $\{\infty\}$ is open exactly when $X$ is compact, so $X$ need not be dense in $X^+$; and when $X$ is empty, $X^+$ is a single point and both of its subsets are open.

## Idea

The new point represents being outside compact regions. In the real line, for instance, both tails belong to any neighbourhood of infinity once one goes far enough in either direction.

A compactification puts a space inside a compact space as a dense subspace. For a noncompact locally compact Hausdorff space $X$, the space $X^+$ is a compact Hausdorff space of this kind, and the sets $\{\infty\}\cup(X\setminus K)$, with $K$ compact in $X$, form a neighbourhood basis at $\infty$. For $X=\mathbb C$ it suffices to take closed discs centred at zero.

## Statements

- [Open sets in the one-point compactification (`OnePoint.isOpen_def`)](open-sets-after-adjoining-infinity.md)
- [Inv Coe](inv-coe.md) — Uses the extra point to define inversion on the whole complex plane.
- [Inv Coe zero](inv-coe-zero.md) — Specifies how inversion uses the new point at the pole.
- [Inv Coe of ne zero](inv-coe-of-ne-zero.md) — Recovers ordinary inversion at the finite points away from the pole.

## In Mathlib

- [Identifying the compactification of a finite-dimensional Hausdorff real topological vector space with its dimension-matched sphere](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactification/OnePoint/Sphere.lean#L32 "onePointEquivSphereOfFinrankEq")
- [The inclusion of a noncompact space into its one-point compactification is a dense embedding](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactification/OnePoint/Basic.lean#L451 "OnePoint.isDenseEmbedding_coe")
- [The complements of closed compact sets, each together with the point at infinity, form a neighbourhood basis there](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactification/OnePoint/Basic.lean#L326 "OnePoint.hasBasis_nhds_infty")
