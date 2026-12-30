# Intrinsic convexity of an abstract polyhedral surface

Take a nonempty finite family of convex Euclidean polygons, each with at least three vertices and including its interior. A side may be divided into finitely many segments of positive length, with each subdivision point counted as a corner of angle $\pi$. Pair all sides of the resulting polygons and identify the two sides of each pair by an isometry from one onto the other. Suppose the quotient $S$ is a connected topological surface without boundary.

Equip $S$ with its intrinsic metric: the distance between two points is the infimum of the lengths of polygonal paths joining them. Each such path is a finite chain of segments in the polygons, with consecutive endpoints identified in $S$, and its length is the sum of their Euclidean lengths.

The vertices of $S$ are the images of the polygon corners. For a vertex $v$, let $C(v)$ be the set of corners mapping to $v$, counting distinct corners of the same polygon separately. Write $\alpha_c$ for the interior angle at the corner $c$, in radians. The curvature at $v$ is

$$
\omega(v) = 2\pi - \sum_{c\in C(v)} \alpha_c.
$$

A vertex with $\omega(v)\ne 0$ is a *cone point*. The surface is *intrinsically convex* if $0<\omega(v)<2\pi$ at every cone point. Vertices of curvature zero are allowed.

## Depends on

- [A polyhedral surface from paired polygon sides](paired-side-quotient.md)
- [Vertex classes of polygon corners](corner-classes-of-a-polyhedral-surface.md)
- [Polygonal chain distance on a glued surface](polygonal-chain-distance-on-a-glued-surface.md)
- [The angle of three points](../../angles/euclidean-affine-spaces/unoriented-angles/angles-at-a-point/the-angle-of-three-points.md): the interior angle at a corner.

## Expansion

Check the source for the curvature convention at flat vertices and the path class used for the intrinsic metric. Count each corner occurrence in the fiber, including straight subdivision corners.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*.
