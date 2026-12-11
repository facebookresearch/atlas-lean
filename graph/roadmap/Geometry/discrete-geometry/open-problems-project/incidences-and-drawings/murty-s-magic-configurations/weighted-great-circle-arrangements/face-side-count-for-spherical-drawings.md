# Face-side count for a spherical drawing

Let a finite graph with at least one vertex have a crossing-free drawing on
the sphere $S^2$. Loops and parallel edges are allowed. For a face
$F$, let $s(F)$ count the edge occurrences along its boundary, once for each
side incident with $F$. An edge incident with the same face on both sides
contributes two to that face's count. If $e$ is the number of edges, then

$$\sum_F s(F)=2e,$$

where the sum is over all faces of the drawing.

## Depends on

- [Crossing-free finite graph drawings on the sphere](crossing-free-graph-drawings-on-the-sphere.md)

## Proof depends on

- [Stereographic partial diffeomorphism](../../../../../differential-geometry/differentiable-manifolds/riemannian-geometry/conformal-classes-of-riemannian-metrics/stereographic-partial-diffeomorph.md), using its underlying homeomorphism away from the projection pole.
- [A punctured ball is connected](../../../../../../Analysis/banach-spaces/normed-spaces/path-connectedness-in-normed-spaces/is-connected-ball-diff-singleton.md), for a disk in a local chart at the pole.

## Sources

- J. A. Bondy and U. S. R. Murty, [*Graph Theory with Applications*](https://www.westga.edu/~xu/math4483/GTWA.pdf), North-Holland, 1976 (fifth printing, 1982). Section 1.1 (pp. 1, 3) includes loops and parallel edges in the graph convention. Section 9.2 (p. 140) counts cut edges twice in the face degree and uses projection from inside a face in the proof of Theorem 9.3. Theorem 9.4 (p. 142) gives the sum of face degrees for plane graphs.
- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy), §1.3: the spherical view of plane drawings (pp. 3–4, Fig. 1.3), the two cases for the faces on the sides of an edge in the proof of Theorem 1.3 (p. 4), and the boundary-edge count for a connected simple plane graph in the proof of Theorem 1.4 (p. 4).
