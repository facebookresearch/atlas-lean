# The Jacobi symbol `(a / 4|a| - 1)`

For a nonzero integer `a`,
`jacobiSym a (4 * a.natAbs - 1) = a.sign`: it is `1` for `0 < a` and `-1` for `a < 0`. The
hypothesis `a ≠ 0` is needed: for `a = 0` the left side is `jacobiSym 0 0 = 1`, while
`Int.sign 0 = 0`.
