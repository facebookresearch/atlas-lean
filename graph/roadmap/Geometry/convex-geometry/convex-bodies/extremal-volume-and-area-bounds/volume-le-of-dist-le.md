# Isodiametric inequality for a distance bound

If all points of a set `s ⊆ ℝᵈ` are
pairwise at distance at most `D`, then the (outer) volume of `s` is at most
`ENNReal.ofReal ((D / 2) ^ d)` times the volume of the unit ball. If `D < 0`, then `s` is empty
(each of its points is at distance `0` from itself), so the bound holds trivially; for `D ≥ 0` it
is the volume of a closed ball of radius `D / 2`.
