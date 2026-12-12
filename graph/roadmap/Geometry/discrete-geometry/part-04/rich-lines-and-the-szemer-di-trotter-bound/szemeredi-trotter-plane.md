# Szemeredi Trotter plane

The Szemerédi–Trotter incidence bound in the plane: there is a constant `C > 0` such that for
every finite set `P` of points and every finite set `L` of lines, each the affine span of two
distinct points, the number `I` of pairs `(p, ℓ)` with `p ∈ P`, `ℓ ∈ L` and `p ∈ ℓ` satisfies
`I ≤ C * (|P| ^ (2 / 3) * |L| ^ (2 / 3) + |P| + |L|)`. The proof draws the incidence graph by
straight segments (`planeIncidenceDrawing`) and applies the cubic crossing bound.
