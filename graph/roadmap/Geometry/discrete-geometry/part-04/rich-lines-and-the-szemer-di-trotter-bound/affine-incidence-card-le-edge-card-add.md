# Affine incidence card le edge card add

For a finite set `P` of points of an affine space and a finite family `L` of lines spanned by
pairs of points, the number of incidences is at most the number of edges of the incidence graph
on `P` (consecutive points of `P` on each line, for a fixed linear order on `P`) plus the number
of lines. The intersection hypothesis of the abstract bound holds because two distinct such lines
share at most one point (`line_eq_of_two_points`); the ambient space need not be finite.
