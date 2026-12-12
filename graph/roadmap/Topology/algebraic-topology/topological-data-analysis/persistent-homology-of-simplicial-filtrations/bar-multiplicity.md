# Number of bars of a barcode

For a family `K : ℕ → PreAbstractSimplicialComplex V`, a
last index `m` and `k, a, b ∈ ℕ`, let `β(i, j) = dim Hₖ^{j-i}(Kᵢ)` for `j ≤ m` and
`β(i, m + 1) = 0`. The number of bars `[xₐ, x_b)` in dimension `k` is
`μ(a, b) = β(a, b - 1) - β(a, b) - β(a - 1, b - 1) + β(a - 1, b)`, computed in `ℤ` and
truncated at `0` (`Int.toNat`). The index `b = m + 1` encodes the death value `∞`.

## Sources

- H. Edelsbrunner, J. Harer, *Computational Topology: An Introduction*, AMS 2010, Chapter VII, p. 152 (the multiplicities `μ_p^{i,j}`), the reference given for persistent homology by Z. Cang, L. Mu, G.-W. Wei, PLoS Comput. Biol. 14 (2018) e1005929, Methods, "Persistent homology".
