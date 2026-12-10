# The length distance dominates the distance

For all points `x` and `y` of a
pseudo-extended-metric space, `edist x y ≤ inducedLengthEdist x y`: every path from `x` to `y` has
length at least the distance between its endpoints.

Here `X` is a pseudo-extended-metric space, the length of a path is its total variation (the
supremum over finite monotone sequences of parameters of the sums of extended distances between
consecutive points), and the induced length distance `inducedLengthEdist x y` is the infimum of the
lengths of all paths from `x` to `y`. For points joined by no path, see
`Metric.inducedLengthEdist_eq_top_of_isEmpty`.
