# Every operand of the subset-sum phase is below `2 q`, for `q > 0`

For a positive quota
`q`, write `xs` for the capped weights of the players other than `i` and `Lₖ` for the list of sums
the phase saves after `k` of them. Then every capped weight is at most `q`; for every
`k < |xs|`, every entry `z` of `Lₖ` and its shift `z + xs[k]` are below `2 q`; every entry of the
final list is below `q`; and the final sum `r + wᵢ'` of the computed maximum and `i`'s capped
weight is below `2 q`.
