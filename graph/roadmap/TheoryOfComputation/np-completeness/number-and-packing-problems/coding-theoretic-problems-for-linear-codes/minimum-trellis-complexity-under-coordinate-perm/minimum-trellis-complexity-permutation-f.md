# Minimum Trellis Complexity Permutation Feasible

Some ordering `(e₁, …, eₙ) = (π 0, …, π (n - 1))` of the coordinates has width at most `w`:
for every `1 ≤ t ≤ n`, the initial segment `X = {e₁, …, eₜ}` (the coordinates `j` with
`π⁻¹ j < t`) satisfies `r(X) + r(E - X) ≤ w + r(E)`, i.e. `λ(X) ≤ w`.
