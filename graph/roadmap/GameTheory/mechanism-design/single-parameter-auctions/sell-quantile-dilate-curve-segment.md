# Selling quantile on the linear-tail price range

Let `c > 0`, `r` be concave on `[0, 1]`
with `r(1) ≥ 0`, `u ≥ 1`, `a = virtualQuantile r c ∈ (0, 1)`, and `r*(a) > 0` where `r* =
dilateCurve r c u a`, `K = segK r c u = r*(a) / (1 - a)`, and `v* = segV r c u = r*(a) / a`.
Then for every `p ∈ (0, v*]`, `sellQuantile r* p = K / (K + p)`.
