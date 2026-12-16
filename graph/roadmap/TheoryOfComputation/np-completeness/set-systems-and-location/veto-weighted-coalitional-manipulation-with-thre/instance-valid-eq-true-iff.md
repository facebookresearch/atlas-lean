# What the validity test decides

For every bit string `x`, `instanceValid x = true` if
and only if there are `S`, `T` and `p` with `bitDecode x = some (S, T, p)`, the ranking `v.1`
of every vote `v ∈ S` a permutation of `[0, 1, 2]`, and `p < 3`. The weights in `S` and `T` are
unconstrained, and `x` may carry noncanonical number payloads: the statement is about the
decoded tuple, not about `x` being `bitEncode (S, T, p)`.
