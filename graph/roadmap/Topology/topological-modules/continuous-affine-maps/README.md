# Continuous affine maps

Let $P,Q$ be nonempty affine spaces over modules $V,W$ over the same ring $R$: their additive groups act freely and transitively by translations. Equip $P,Q$ with topologies. A continuous affine map consists of a continuous function $f:P\to Q$ with an $R$-linear part $L:V\to W$ such that $f(v+p)=L(v)+f(p)$ for every vector $v$ and point $p$. No topology on the translation modules is required here.

## Idea

Once the image of one point is fixed, the linear part determines the rest of the map. It governs differences of points without the need to select permanent origins.

## Statements

- [Continuous maps with an affine law (`ContinuousAffineMap`)](continuous-maps-with-an-affine-law.md)

## In Mathlib

- [Affine bijections continuous in both directions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/ContinuousAffineEquiv.lean#L41 "ContinuousAffineEquiv")
- [Inclusion of a nonempty affine subspace as a continuous affine map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/AffineSubspace.lean#L31 "AffineSubspace.subtypeA")
