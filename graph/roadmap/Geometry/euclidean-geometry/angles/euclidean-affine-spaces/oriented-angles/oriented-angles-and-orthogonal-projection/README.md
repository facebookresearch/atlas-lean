# Oriented angles and orthogonal projection

In an oriented Euclidean affine plane, let $S$ be an affine subspace whose direction admits orthogonal projection. Take points $X\notin S$ and $Y\in S$, and let $H$ be the perpendicular projection of $X$ onto $S$. If $Y\ne H$, the turn from $HX$ to $HY$ is either $+\pi/2$ or $-\pi/2$ modulo $2\pi$.

## Idea

At the foot $H$, one ray points back to $X$ and the other along the subspace towards $Y$. The two signs distinguish the two senses of a quarter-turn between these rays.

Source: Mathlib, [`EuclideanGeometry.oangle_self_orthogonalProjection`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Oriented/Projection.lean#L28 "EuclideanGeometry.oangle_self_orthogonalProjection").

## Statements

- [The signed right angle at the foot of a projection](angle-at-the-foot.md)
- [Doubling the angle at the foot of a projection](doubling-the-angle.md)

## Background

- [Oriented angles in the Euclidean plane](../oriented-angles-in-the-euclidean-plane/README.md)
