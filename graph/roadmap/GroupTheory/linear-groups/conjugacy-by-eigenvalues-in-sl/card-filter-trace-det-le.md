# Few matrices share a trace and a determinant

Over a finite field with `q` elements, at most
`q² + q` matrices of `M₂(F)` have a given trace `t` and determinant `d`. Such a matrix is determined
by its diagonal entry `a`, which fixes the other one, and by the entry `b` above the diagonal: if
`b ≠ 0`, `b c = a (t - a) - d` fixes the entry `c` below it, giving at most `q (q - 1)` matrices;
if `b = 0`, then `a` is a root of `X² - t X + d`, so there are at most `2 q` of them, determined by
`a` and `c`.
