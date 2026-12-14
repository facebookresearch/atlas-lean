# Plane Incidence Drawing num Crossings le

The straight-line drawing `planeIncidenceDrawing P L hline` has at most `|L| ^ 2` crossings.
Each crossing `(x, p, q, r, s)` determines an ordered pair of different lines of `L` carrying its
two edges, and that pair determines the crossing: different lines meet in at most one point, and two
edges that are consecutive on one line share no point away from the vertices. The hypothesis `hline`
says that every line of `L` is the affine span of two points.
