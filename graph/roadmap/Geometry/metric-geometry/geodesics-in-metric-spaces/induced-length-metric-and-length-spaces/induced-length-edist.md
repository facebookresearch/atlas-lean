# Induced length distance

For points `x` and `y` of a pseudo-extended-metric space `X`,
`inducedLengthEdist x y ∈ [0, ∞]` is the infimum, over all continuous paths `γ : [0, 1] → X` from
`x` to `y`, of the length of `γ`, defined as its total variation: the supremum over finite monotone
sequences of parameters of the sums of extended distances between consecutive points. This is the
induced length metric of Alexander, Kapovitch and Petrunin, *Alexandrov geometry: foundations* (AMS
GSM 236, 2024; arXiv:1903.08539v6, Section "Length spaces"). For points joined by no path, see
`Metric.inducedLengthEdist_eq_top_of_isEmpty`.
