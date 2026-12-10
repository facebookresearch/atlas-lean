# Zero replacement

**Zero replacement** of a measure `ν` on `ℕ` with overlooking probability `p ∈ [0, 1]`,
endpoints included: the measure `∑_{j ≥ 0} (p ν{0})ʲ ((1 - p) ν|_{0} + ν|_{ℕ ∖ {0}})`, where
`ν|_{0}` and `ν|_{ℕ ∖ {0}}` are the restrictions of `ν` to `{0}` and to `ℕ ∖ {0}`. For a probability
measure `ν` with `p ν{0} < 1` it is the law of the retained value when each zero drawn from `ν` is
overlooked with probability `p` and replaced by a fresh draw from `ν`, until a value is retained:
the `j`-th term accounts for `j` overlooked zeros followed by a retained value, a zero kept with
probability `1 - p` or a nonzero value. For every measure `ν`, finite or not, the formula defines a
measure.

The source's version: Lloyd-Smith deletes each zero of a negative binomial sample with probability
`p_z` and replaces it by another negative binomial variate, which is again replaced with
probability `p_z` if it is also zero, until each remaining zero has avoided replacement once.

## Sources

- J. O. Lloyd-Smith, "Maximum likelihood estimation of the negative binomial dispersion parameter for highly overdispersed data, with applications to infectious diseases", PLoS ONE 2(2) (2007) e180 (the version read), Methods, section 2.1.3; the sum over overlooked zeros is derived here.
