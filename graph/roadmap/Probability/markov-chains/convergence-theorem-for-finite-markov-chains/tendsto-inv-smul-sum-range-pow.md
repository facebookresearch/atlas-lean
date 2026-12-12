# Cesàro limit of the powers of a stochastic matrix with a unique stationary distribution

Let `P` be a row-stochastic matrix on a finite state space `S` and suppose that `π` is its only
stationary distribution: every `w : S → ℝ` with `w ≥ 0`, `∑ i, w i = 1` and `w ᵥ* P = w` equals
`π`. Then the Cesàro means `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, P ^ k` tend, as `n → ∞`, to the
matrix all of whose rows are `π`. No aperiodicity is assumed.

## Sources

- derived here, from `MathlibExt.Probability.AbelResolvent.tendsto_of_tendsto_mul_sub`: for `n ≥ 1` the Cesàro mean `C` of the first `n` powers is row-stochastic, as a convex combination of the row-stochastic matrices `P ^ k`, and `C * P - C = (n : ℝ)⁻¹ • (P ^ n - 1)` tends to `0`.
