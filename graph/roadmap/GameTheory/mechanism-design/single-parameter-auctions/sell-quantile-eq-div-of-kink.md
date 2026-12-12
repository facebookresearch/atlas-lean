# Selling quantile of a kinked affine curve

Let `r` be concave on `[0, 1]` with `r(0) ≥
0`, affine `r(q) = b + m * q` on `[0, Q]` with `b > 0`, `Q ∈ (0, 1)`, `β * Q = b + m * Q`, and
`rightSlope r Q < m` (a kink at `Q`). For every `p > β`, `sellQuantile r p = b / (p - m)`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Definition 2 and Case I.1, give the corresponding left-CDF formula `1 - b / (p - m)` for the value distributions in their setting; the curve statement here is derived.
