# The raw revenue curve is `r` on `(0, 1)`

If `r` is continuous and concave on `[0, 1]`
with `r(0) ≥ 0`, then `revenueCurve (valueLaw r) q = r(q)` for every `q` with `0 < q ≤ 1`. Nothing
is claimed at `q = 0`: there `revenueCurve (valueLaw r) 0 = 0` by definition, which differs from
`r(0)` when `r(0) > 0`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §2.3 defines the curve at positive quantiles separately from its endpoint. The equality here is derived from the library’s quantile-price formula for `valueLaw`.
