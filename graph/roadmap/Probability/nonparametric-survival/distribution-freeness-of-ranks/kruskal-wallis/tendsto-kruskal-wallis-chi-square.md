# The chi-square limit

Let `C ≥ 2`, and for each `m` let `g m` be
an assignment of `N_m` positions to `C` samples of sizes `n_i(m)`, with `N_m → ∞` and
`n_i(m) / N_m → ν_i > 0` for every `i`. Then under the uniform law on rankings, the Kruskal–Wallis
statistic converges in distribution to the chi-square law with `C - 1` degrees of freedom: for
every bounded continuous `f : ℝ → ℝ`, the null mean of `f(H)` tends to `∫ f dχ²_{C-1}`.

Under the permutation null, ranks have the same law as the ranks of independent uniform
observations. After centering across the pooled sample, replacing normalized ranks by those
observations has vanishing mean-square error in each group contrast. The standardized sums of the independent uniforms on disjoint group fibers converge
jointly to independent standard normals; the pooled ranks themselves are dependent. Centering removes the direction with coordinates
`√ν_i`, leaving a squared Gaussian projection of dimension `C - 1`.

## Sources

- W. H. Kruskal, "A nonparametric test for the several sample problem", Ann. Math. Statist. 23 (1952) 525–540, pp. 527–528, Section 4 (via the Wald–Wolfowitz permutation central limit theorem).
- NIST Dataplot, [*Kruskal Wallis*, Description](https://www.itl.nist.gov/div898/software/dataplot/refman1/auxillar/kruskwal.htm), for the pooled-rank statistic and the chi-square approximation under identical group distributions.
- Kruskal–Wallis, *Use of ranks in one-criterion variance analysis* (not read; unverified).
