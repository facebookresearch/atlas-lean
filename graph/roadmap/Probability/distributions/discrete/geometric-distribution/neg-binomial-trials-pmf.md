# Negative binomial number of trials

For `r d : ℕ` and `p : ℝ`,
`negBinomialTrialsPMF r p d = C(d - 1, r - 1) p ^ r (1 - p) ^ (d - r)` if `r ≤ d`, and
`negBinomialTrialsPMF r p d = 0` if `d < r`, with natural-number subtraction. At `r = 0` the
value is `(1 - p) ^ d` for every `d`.

## Sources

- N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley (2005), Chapter 5, "Negative Binomial Distribution", pp. 208–250.
