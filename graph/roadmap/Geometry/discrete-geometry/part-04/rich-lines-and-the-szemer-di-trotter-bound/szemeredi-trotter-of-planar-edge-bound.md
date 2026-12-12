# Szemeredi Trotter of planar edge bound

Suppose that for all finite `P` and `L` (each line the affine span of two points, `hline`),
every set `E` of edges of the incidence graph with all endpoints in `t` and no crossing of the
incidence drawing with both edges in `E` has at most `3 * |t|` elements (`hplanar`). Then the
Szemerédi–Trotter bound of `szemerediTrotter_plane` holds: `CrossingDeletion.cubic_bound` turns
`hplanar` into the crossing bound with `C = 1 / 64`, and
`szemerediTrotter_of_incidence_crossing_inequality` finishes.
