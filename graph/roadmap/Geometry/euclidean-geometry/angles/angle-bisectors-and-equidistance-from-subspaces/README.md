# Angle bisectors and equidistance from subspaces

Let $A_1,A_2$ be affine subspaces of an affine space over a real inner product space, with both direction spaces admitting orthogonal projection. Take $v$ in their intersection and any point $p$. If $q_i$ is the orthogonal projection of $p$ onto $A_i$, then $d(p,q_1)=d(p,q_2)$ if and only if $\angle pvq_1=\angle pvq_2$. These are unoriented angles, taken as $\pi/2$ if either arm has zero length.

## Idea

The two projection triangles share the segment from the common vertex to the point. The distances being compared are the legs opposite the angles at that vertex.

## Statements

- [Equal angles and equal projection distances](equal-angles-and-equal-projection-distances.md) — `EuclideanGeometry.dist_orthogonalProjection_eq_iff_angle_eq`.

## In Mathlib

- [The incentre halves the angle at a vertex of a triangle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Incenter.lean#L280 "Affine.Triangle.angle_incenter_eq_angle_div_two")
