# Extended Euclidean Cross Ratio

The cross ratio `d(u, x) d(v, y) / (d(u, v) d(x, y))` of four points of `OnePoint E`, for the
extended distance `d` of `extendedEuclideanDistance`, so that a factor `d(p, ∞)` with `p` finite
counts as 1. When `u = v` or `x = y` the denominator vanishes and the value is 0, by Lean's
convention for division by zero; Ratcliffe defines the cross ratio only for `u ≠ v` and `x ≠ y`.
