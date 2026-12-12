# Barcode of a filtration

For a family `K : ℕ → PreAbstractSimplicialComplex V`,
filtration values `x : ℕ → ℝ`, a last index `m` and a dimension `k`, the multiset of bars of
degree `k` with `barMultiplicity K m k a b` copies of the bar with birth `xₐ` and death `x_b`
(death `∞` when `b = m + 1`), for `1 ≤ a ≤ m` and `a < b ≤ m + 1`. A pair whose birth is not
less than its death contributes no bar.

## Sources

- Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods, "Persistent homology" (a class born at `xᵢ` and dying at `xⱼ` gives the interval `[xᵢ, xⱼ)`; the intervals in dimension `k` form the `k`-th barcode).
