# The polar of a point

In an affine space over a real inner product space, let $c$ and $r$ be the centre and real radius of a sphere. For a point $p$, let $q$ be its inverse in this sphere. The polar of $p$ is the translate through $q$ of the subspace perpendicular to $q-c$. Here $q=c+(r/d(p,c))^2(p-c)$, with division by zero interpreted as zero.

## Idea

Inversion first locates the foot of the perpendicular. If this foot is the centre, its radius vector is zero, so the polar is the entire ambient space.

## Statements

- [The polar affine subspace](the-polar-affine-subspace.md) — `EuclideanGeometry.Sphere.polar`.

## In Mathlib

- [The pole obtained by inverting the projection of the centre onto a nonempty affine subspace admitting orthogonal projection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/PolePolar.lean#L44 "EuclideanGeometry.Sphere.pole")
