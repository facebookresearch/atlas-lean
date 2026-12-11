# Convergence of the normalized linear flow

Let `W` be a real square matrix on a nonempty
finite index type whose off-diagonal entries are nonnegative and whose off-diagonal support is
strongly connected, and let `u` have positive entries with `uᵀ W = r uᵀ`. Then every
`x : ℝ → (ι → ℝ)` with `x' = xᵀ W - (∑ₖ (xᵀ W)ₖ) xᵀ` at every `t ≥ 0`, whose initial value has
nonnegative entries with `∑ᵢ xᵢ(0) = 1`, satisfies `x(t) → u / ∑ᵢ uᵢ` as `t → ∞`.

Dalmau (2017), Proposition 2.1, states this for Eigen's quasispecies matrix `W = diag(f) M`,
which has positive entries.

## Sources

- derived here from `IsSupportIrreducible.tendsto_normalize` through the substitution `z = e^{∫₀ᵗ φ} x`, `φ = ∑ₖ (xᵀ W)ₖ`, which solves `z' = zᵀ W`; J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2, Proposition 2.1.
