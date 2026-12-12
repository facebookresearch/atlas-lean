# Selling quantile of a curve affine up to its cutoff

If `r` is continuous on `[0, 1]`
with `r(0) ≥ 0`, `Q = sellQuantile r β > 0`, `r(q) = b + m * q` on `[0, Q]` with `b ≥ 0`, and `β
* Q = b + m * Q`, then for every `p > β`, `sellQuantile r p = b / (p - m)`. No kink is needed.

## Sources

- Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Definition 2 and Case I.1, give the corresponding left-CDF formula `1 - b / (p - m)` for the value distributions in their setting; the curve statement here is derived.
