# Selling quantile after the raise

Let `r` be continuous and concave on `[0, 1]`, with
`r(0) ≥ 0`. Suppose `0 < Q < 1`, `r(q) = b + m * q` on `[0, Q]`, `b > 0`, `β * Q = r(Q)` and
`rightSlope r Q < m`. For some `0 < a < 1`, suppose `r` is nondecreasing on `[0, a]` and `r(q) =
r(a) * (1 - q) / (1 - a)` on `[a, 1]`. If `b < c ≤ b + Q * (m - rightSlope r Q)` and `p > β`,
then `sellQuantile (interceptHull r c) p = c / (p - σ)`, where `σ = (r(Q) - c) / Q`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Definition 2 and Case I.1, give the corresponding left-CDF formula for the value distributions in their setting; the curve statement here is derived.
