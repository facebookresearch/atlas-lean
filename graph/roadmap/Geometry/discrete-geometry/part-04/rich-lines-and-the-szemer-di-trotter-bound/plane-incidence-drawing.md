# Plane Incidence Drawing

The straight-line drawing of `planeIncidenceGraph P L`: each vertex is drawn at its coordinates
and each edge `p q` as the straight segment from `p` to `q` (`planeEdgePath`). The hypothesis
`hline` says that every line of `L` is the affine span of two points (not necessarily distinct); it
is what makes two edges meet in finitely many points (`planeIncidenceGraph_finite_intersection`),
so that the recorded set of crossings (`planeCrossings`) is finite.
