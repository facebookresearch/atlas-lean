# Gram det eq sum minors

For a real `n × m` matrix, `det (A * A.transpose)` is the sum of squares of the
`n × n` minors selected by `n`-element column subsets. When `n > m` the sum is
empty and the determinant is zero. This is the real Gram identity used in the upstream formalization of
Richard Kenyon's *Tiling a rectangle with the fewest squares* (1994),
<https://arxiv.org/abs/math/9411215>.
