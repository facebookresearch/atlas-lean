# Chord Current

The signed current along chord `l` through time `t`, as a limit over uniform partitions.
For each `n`, split `[0, t]` into the `n + 1` intervals with endpoints `t k / (n + 1)` and
`t (k + 1) / (n + 1)`, `k = 0, …, n`, and add `M.increment l a b` over them, where `a` and `b`
are the path's states at the left and right endpoints: `1` when `(a, b) = M.chord l`, `-1`
when `(b, a) = M.chord l`, and `0` otherwise. Both `0` and `t` are sampled. The current is the
limit of these sums as `n → ∞`; when they have no limit, it is the unspecified value that
`limUnder` gives.
