# Tangency to a sphere at a point

Let $S$ have centre $c$ and real radius $r$ in an affine space over a real inner product space. An affine subspace $A$ is tangent to $S$ at $p$ when $d(p,c)=r$, $p$ belongs to $A$, and $A$ is contained in the affine subspace through $p$ perpendicular to $p-c$.

## Idea

The last condition tests every direction in the subspace, not just one line. When $p=c$, the radius vector is zero and imposes no restriction on directions.

## Statements

- [Tangency of an affine subspace](tangency-of-an-affine-subspace.md) — `EuclideanGeometry.Sphere.IsTangentAt`.

## In Mathlib

- [The affine subspace through a point perpendicular to its radius vector](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/OrthRadius.lean#L40 "EuclideanGeometry.Sphere.orthRadius")
