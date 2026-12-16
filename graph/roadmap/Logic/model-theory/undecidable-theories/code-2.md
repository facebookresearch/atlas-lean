# Code

The code of a matrix is `Nat.pair t c`, with tag `t = 0, …, 5` in constructor order and `c`
equal to `0` for `bot`, `Nat.pair i j` for `pointEq i j`, `Nat.pair a.code b.code` for
`scalarEq a b`, `lt a b` and `conj a b`, and `a.code` for `neg a`.
