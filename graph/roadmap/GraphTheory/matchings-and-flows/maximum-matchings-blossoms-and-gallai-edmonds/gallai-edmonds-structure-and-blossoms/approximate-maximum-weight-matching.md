# Is Approximate Maximum Weight Matching

A `(1 - ε)`-approximate maximum weight matching. Here `G` is a finite simple graph (its
vertex type is finite), `w` gives each edge of `G` a nonnegative real weight, and `w(M)` is
`matchingWeight w M`, the sum of `w(e)` over the edges `e` of `M`, each undirected edge counted
once. `M` is a `(1 - ε)`-approximate maximum weight matching if `M` is a matching of `G`,
`0 < ε < 1`, and `(1 - ε) w(M') ≤ w(M)` for every matching `M'` of `G`.

The cardinality version is `IsApproximateMaximumMatching`, and
`integer_weight_approximation_is_optimal` states when such a matching is optimal for bounded
integer weights.

## Sources

- R. Duan and S. Pettie, "Linear-Time Approximation for Maximum Weight Matching", Journal of the ACM 61 (2014), §1, p. 1:2, for δ-approximate matchings, whose weight is at least δ times the optimum, with δ ∈ [0, 1]; writing δ = 1 - ε with 0 < ε < 1 is this definition's convention.
