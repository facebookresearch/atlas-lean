# The value of `jacobiChar a` at `-1`

For a nonzero integer `a`,
`jacobiChar a (-1) = a.sign`. The hypothesis `a ≠ 0` is needed, as `Int.sign 0 = 0` while the
value of a Dirichlet character at `-1` is never `0`.
