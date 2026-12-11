# Face-side count for a spherical drawing

Let a finite connected graph with at least one edge have a crossing-free
drawing on the sphere $S^2$. Loops and parallel edges are allowed. For a face
$F$, let $s(F)$ count the edge occurrences along its boundary, once for each
side incident with $F$. An edge incident with the same face on both sides
contributes two to that face's count. If $e$ is the number of edges, then

$$\sum_F s(F)=2e,$$

where the sum is over all faces of the drawing.

## Depends on

- [Crossing-free finite graph drawings on the sphere](crossing-free-graph-drawings-on-the-sphere.md)

## Proof depends on

- [Stereographic partial diffeomorphism](../../../../../differential-geometry/differentiable-manifolds/riemannian-geometry/conformal-classes-of-riemannian-metrics/stereographic-partial-diffeomorph.md), using its underlying homeomorphism away from the projection pole.

## Expansion

Derived here, not stated by the cited sources: project stereographically from
an interior point of a face, as in the proof of Bondy and Murty's Theorem 9.3.
Removing that point does not split the face: paths through it can detour
inside a small disk in the face. That face becomes the unbounded plane face,
and every other face maps to a bounded plane face. The projection preserves
all edges and which face lies on each side of each edge, including two sides
incident with the same face. Thus the spherical side counts are the plane
face degrees in Theorem 9.4, which sum to $2e$.

## Sources

- J. A. Bondy and U. S. R. Murty, [*Graph Theory with Applications*](https://www.westga.edu/~xu/math4483/GTWA.pdf), North-Holland, 1976 (fifth printing, 1982). Section 1.1 (pp. 1, 3) includes loops and parallel edges in the graph convention. Section 9.2 (p. 140) counts cut edges twice in the face degree and uses projection from inside a face in the proof of Theorem 9.3. Theorem 9.4 (p. 142) gives the sum of face degrees for plane graphs.
- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy), §1.3: the spherical view of plane drawings (pp. 3–4, Fig. 1.3), the two cases for the faces on the sides of an edge in the proof of Theorem 1.3 (p. 4), and the boundary-edge count for a connected simple plane graph in the proof of Theorem 1.4 (p. 4).
