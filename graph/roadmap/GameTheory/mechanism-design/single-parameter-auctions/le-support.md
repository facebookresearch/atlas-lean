# Supporting line of a concave curve

If `r` is concave on `[0, 1]` and `q ∈ (0, 1)`, then
for every `y ∈ [0, 1]`, `r(y) ≤ r(q) + ∂₊r(q) (y - q)`, where `∂₊r(q) = rightSlope r q`.

The point `q` must be interior: at an endpoint the one-sided derivative can be infinite or
missing. Mathlib provides the secant comparisons used in the proof
(`ConcaveOn.slope_le_of_hasDerivWithinAt_Ioi`, `ConcaveOn.leftDeriv_le_slope`).
