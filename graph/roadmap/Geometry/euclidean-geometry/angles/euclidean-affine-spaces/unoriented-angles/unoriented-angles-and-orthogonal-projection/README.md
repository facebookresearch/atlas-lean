# Unoriented angles and orthogonal projection

In an affine space with the metric of its real inner product model, fix a point $Q$ of an affine subspace $S$. Suppose every vector of the model space is a sum of a vector in the direction space of $S$ and one perpendicular to it. If $H$ is the orthogonal projection of any point $X$ onto $S$, then the angle $\angle XHQ$ is $\pi/2$, even if $X$ or $Q$ equals $H$.

## Idea

Picture the angle from the foot of the projection. One displacement goes back to the point being projected; the other stays in the subspace.

Source: [Mathlib, `EuclideanGeometry.angle_self_orthogonalProjection`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/Projection.lean#L29 "EuclideanGeometry.angle_self_orthogonalProjection").

## Statements

- [The angle at the foot of an orthogonal projection](the-angle-at-the-foot-of-an-orthogonal-projection.md)
- [Projection distance from an angle in the original space](projection-distance-from-an-angle-in-the-original-space.md)

## Background

- [Angles at a point](../angles-at-a-point/README.md)
- [Right-triangle ratios for unoriented angles](../right-triangle-ratios-for-unoriented-angles/README.md)
