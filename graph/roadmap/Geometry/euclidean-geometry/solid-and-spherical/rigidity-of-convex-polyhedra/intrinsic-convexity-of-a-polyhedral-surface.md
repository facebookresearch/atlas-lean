# Intrinsic convexity of an abstract polyhedral surface

Take a nonempty finite family of convex Euclidean polygons, each with at least three vertices and including its interior. A side may be divided into finitely many segments of positive length, with each subdivision point counted as a corner of angle $\pi$. Pair all sides of the resulting polygons and identify the two sides of each pair by an isometry from one onto the other. Suppose the quotient $S$ is a connected topological surface without boundary.

Equip $S$ with its intrinsic metric: the distance between two points is the infimum of the lengths of polygonal paths joining them. Each such path is a finite chain of segments in the polygons, with consecutive endpoints identified in $S$, and its length is the sum of their Euclidean lengths.

The vertices of $S$ are the images of the polygon corners. For a vertex $v$, let $C(v)$ be the set of corners mapping to $v$, counting distinct corners of the same polygon separately. Write $\alpha_c$ for the interior angle at the corner $c$, in radians. The curvature at $v$ is

$$
\omega(v) = 2\pi - \sum_{c\in C(v)} \alpha_c.
$$

A vertex with $\omega(v)\ne 0$ is a *cone point*. The surface is *intrinsically convex* if $0<\omega(v)<2\pi$ at every cone point. Vertices of curvature zero are allowed.

## Depends on

- [Convex polygons](../../../discrete-geometry/part-01/convex-and-general-position-of-point-sets/is-convex-polygon.md): the cyclic vertex lists of the faces.
- [The angle of three points](../../angles/euclidean-affine-spaces/unoriented-angles/angles-at-a-point/the-angle-of-three-points.md): the interior angle at a corner.
- [Isometry](../../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/exact-preservation-of-extended-distances.md): the distance-preserving side identifications.
- [Quotient topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Topological manifold](../../../../Topology/manifolds-geometric-topology/topological-manifold.md): dimension two.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

None for the angle condition on a given surface.

## Expansion

The paired-side quotient, its vertex classes and the construction of its intrinsic metric still need separate definitions.

## Sources

§37.1:

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*, Theorem 37.1 (Alexandrov existence theorem) with the definition of intrinsically convex surfaces in §37.1, proved there from the mapping lemma (Theorem 41.8) and Theorem 27.7.
