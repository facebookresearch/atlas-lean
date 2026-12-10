# Half Cut

The answer of `V` to the cut query `cut(0, 1/2)`: the least point `y ∈ [0, 1]` such that
`[0, y]` is worth `1/2` (`RWValuation.isLeast_halfCut`). The fallback `0` is never used, as the
whole cake is worth one (`RWValuation.eval_zero_one`).
