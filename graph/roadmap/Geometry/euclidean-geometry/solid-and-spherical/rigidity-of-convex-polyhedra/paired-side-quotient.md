# A polyhedral surface from paired polygon sides

Take a nonempty finite family of filled convex polygons $P_i$ in the Euclidean plane, each given by a cyclic list of at least three extreme vertices. Subdivide each side into finitely many closed segments of positive length with disjoint relative interiors. The endpoints, including subdivision points, are the corners. A side left intact counts as one segment.

Partition the segment occurrences into pairs. For each pair choose a surjective isometry $h$ from one segment to the other. In the disjoint union of the polygons, let $\sim$ be the least equivalence relation containing

$$
(i,x)\sim(j,h(x))
$$

for every point $x$ of each paired domain segment in $P_i$ with partner in $P_j$. The indices may agree; the segment occurrences in a pair are distinct.

The paired-side quotient is the set $S$ of equivalence classes. Write $q_i(x)$ for the class of $(i,x)$. A subset $V$ of $S$ is open exactly when every $q_i^{-1}(V)$ is relatively open in $P_i$. For an abstract polyhedral surface require this quotient to be a connected topological manifold of dimension two without boundary.

## Depends on

- [Convex polygons](../../../discrete-geometry/part-01/convex-and-general-position-of-point-sets/is-convex-polygon.md): the original vertices before subdivision.
- [Closed segment in the plane](../../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/segment.md)
- [Isometry](../../../../Topology/metric-spaces/isometries-of-extended-pseudometric-spaces/exact-preservation-of-extended-distances.md): the distance-preserving side identifications.
- [Equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)
- [Quotient set](../../../../SetTheory/sets-functions-relations/quotient-set.md)
- [Quotient topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Topological manifold](../../../../Topology/manifolds-geometric-topology/topological-manifold.md): dimension two.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)

## Expansion

Check the source for the conventions on subdivided sides and on pairs from the same polygon. Keep the surface hypothesis separate from the equivalence relation.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*.
