# Positive definite covariance matrix

For real random variables `X i`, `i : ι` (`ι`
finite), each in `L²` of a finite measure `μ`, the matrix with entries `cov[X i, X j; μ]` is
`Matrix.PosDef` if and only if every combination `∑ i, d i * X i` with `d ≠ 0` has positive
variance, because `∑ i, ∑ j, d i * cov[X i, X j; μ] * d j` is the variance of
`∑ i, d i * X i`.
