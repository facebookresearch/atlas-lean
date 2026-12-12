# The length distance is at most the length of any path

For every path `γ` from `x` to `y` in
a pseudo-extended-metric space, `inducedLengthEdist x y` is at most the length (total variation) of
`γ`.

Here `X` is a pseudo-extended-metric space, the length of a path is its total variation (the
supremum over finite monotone sequences of parameters of the sums of extended distances between
consecutive points), and the induced length distance `inducedLengthEdist x y` is the infimum of the
lengths of all paths from `x` to `y`. For points joined by no path, see
`Metric.inducedLengthEdist_eq_top_of_isEmpty`.
