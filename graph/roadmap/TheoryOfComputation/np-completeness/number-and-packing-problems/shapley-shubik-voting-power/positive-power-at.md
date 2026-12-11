# Positive power by subset sums, at a position

For `k < w.length`: remove entry `k`, run the
exact subset-sum procedure on the rest with target `q - 1`, then one counted addition `r + wₖ` and
one counted comparison with `q`. For `k ≥ w.length`, `removeAt` removes nothing and the junk entry
`0` is used.
