# Majorization is mixing of permutations

**Majorization is mixing of permutations** (Nielsen and Chuang, Proposition 12.11). A real
vector `x` is majorized by `y` iff `x` is a convex combination of the vectors obtained from `y` by
permuting its entries, `x = ∑_π w_π P_π y`.

Lean variant: majorization is written out as equal sums together with: every sum of `k` entries of
`x` is at most some sum of `k` entries of `y`. This is AxQM's `Majorize`, which bounds each such sum
by the largest sum of `k` entries of `y`.

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Proposition 12.11; restated from Axiomatic AI's AxQM `majorize_iff_exists_sum_perm` (`AxQM/ToMathlib/Analysis/Convex/Majorization.lean`, Axiomatic-AI/AxQM@2ccf167, Apache-2.0).
