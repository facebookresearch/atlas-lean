# Nine-point circle

For a noncollinear triangle in the Euclidean plane, the nine-point circle passes through
three families of points: the side midpoints, the feet of the altitudes, and the midpoints
between the orthocentre and the vertices. Its radius is half the circumradius.
The construction also defines a sphere for any $n$-simplex in a real inner product affine
space. If $O$, $G$ and $R$ are its circumcentre, centroid and circumradius, the sphere has
centre $O+\tfrac{n+1}{n}(G-O)$ and radius $R/n$. This includes $n=0$, with division by
zero interpreted as zero.

## Idea

Picture one diameter at a time. In a simplex of positive dimension, one endpoint is the
centroid of a face opposite a vertex; the other is the Euler point of that same vertex.

Source: Mathlib, [the diameter pairing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/NinePointCircle.lean#L206 "Affine.Simplex.isDiameter_ninePointCircle").

## Statements

- [The nine-point sphere of a simplex](sphere-of-a-simplex.md)
- [The sphere passes through the centroids of the opposite faces](opposite-face-centroids.md)
- [The sphere passes through the Euler points](euler-points-on-the-sphere.md)
- [A triangle’s Euler points are the midpoints from its orthocentre to its vertices](triangle-euler-point-midpoint.md)
- [The sphere passes through the projections of the Euler points](projected-euler-points.md)
- [The nine-point sphere passes through the feet of a triangle’s altitudes](triangle-altitude-feet.md)
- [An opposite-face centroid and its Euler point are endpoints of a diameter](opposite-face-euler-diameters.md)
- [The nine-point sphere is the circumsphere of the medial simplex](medial-simplex-circumsphere.md)

## In Mathlib

- [Centre in terms of the circumcentre and centroid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/NinePointCircle.lean#L56 "Affine.Simplex.ninePointCircle_center")
- [Radius in terms of the circumradius](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/NinePointCircle.lean#L74 "Affine.Simplex.ninePointCircle_radius")
- [Definition of the Euler point of a vertex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/NinePointCircle.lean#L140 "Affine.Simplex.eulerPoint")
