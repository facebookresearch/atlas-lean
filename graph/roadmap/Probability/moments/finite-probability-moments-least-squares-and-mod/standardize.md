# Standardize

The standardization `(x i - x̄) / s` of data `x : ι → ℝ`, with `x̄ = sampleMean x` and
`s = √(sampleVar x)` the standard deviation with divisor `n = card ι`. Standardized data have mean
`0` (`sampleMean_standardize`) and, unless `x` is constant, variance `1`
(`sampleVar_standardize`); constant data standardize to `0`, by `x / 0 = 0`.
