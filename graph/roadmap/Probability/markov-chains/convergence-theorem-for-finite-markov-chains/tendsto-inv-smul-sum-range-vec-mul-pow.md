# Cesàro limit of the distributions of a finite Markov chain

Let `P` be a row-stochastic
matrix on a finite state space `S` whose only stationary distribution is `π`: every `w : S → ℝ`
with `w ≥ 0`, `∑ i, w i = 1` and `w ᵥ* P = w` equals `π`. Then for every real vector `v₀` with
`∑ i, v₀ i = 1` the Cesàro means `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, v₀ ᵥ* P ^ k` tend to `π` as
`n → ∞`; `v₀` need not be nonnegative. When `v₀` is a probability vector, `v₀ ᵥ* P ^ k` is the
distribution after `k` steps of the chain started from `v₀`.

## Sources

- derived here, from `tendsto_inv_smul_sum_range_pow`, since `v₀ ᵥ* L = (∑ i, v₀ i) • π = π` for the matrix `L` all of whose rows are `π`.
