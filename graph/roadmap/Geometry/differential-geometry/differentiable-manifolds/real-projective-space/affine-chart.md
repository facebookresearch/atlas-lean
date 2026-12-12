# Affine Chart

The affine chart of real projective space of index `i : Fin (n + 1)`. Its source is the
open set of lines whose `i`-th coordinate is nonzero and its target is all of
`EuclideanSpace ℝ (Fin n)`. It sends the line through a nonzero vector `v` with `v i ≠ 0` to
the vector with coordinates `v (i.succAbove k) / v i` for `k : Fin n`, and its inverse sends
`u` to the line through the vector obtained from `u` by inserting `1` at position `i`. Outside
its source, where `p.rep i = 0`, the chart returns `0`, since every coordinate is then a division
by zero.
