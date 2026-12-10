# Augment Flow

For each arc `(a,b)`, add `δ` once if one of the first `n` steps goes from `a` to `b` with spare
forward capacity. Otherwise subtract `δ` once if one goes from `b` to `a` with no spare forward
capacity on `(b,a)`. Leave every other arc unchanged.
