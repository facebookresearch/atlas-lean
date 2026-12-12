# Szemeredi Trotter of incidence crossing inequality

Suppose that for some `C > 0`, for all finite `P` and `L` (each line the affine span of two
points, `hline`) such that the incidence graph has at least `4 * |P|` edges, the incidence drawing
has at least `C * |E| ^ 3 / |P| ^ 2` crossings, where `E` is the edge set of the incidence graph.
Then the Szemerédi–Trotter bound holds, in the form of `szemerediTrotter_plane`. The proof combines
this with `|I| ≤ |E| + |L|` for the number `I` of incidences and with the upper bound `|L| ^ 2` on
the number of crossings (`planeIncidenceDrawing_numCrossings_le`).
