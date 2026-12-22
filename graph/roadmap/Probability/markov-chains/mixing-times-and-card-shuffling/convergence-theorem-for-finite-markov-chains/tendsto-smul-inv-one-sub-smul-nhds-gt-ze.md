# Abel limit of a stochastic matrix with a unique stationary distribution

Let `P` be
row-stochastic and suppose that `π` is its only stationary distribution: every `w ≥ 0` with
`∑ i, w i = 1` and `w ᵥ* P = w` equals `π`. Then the Abel resolvent `u • (1 - (1 - u) • P)⁻¹`
tends, as `u → 0⁺`, to the matrix all of whose rows are `π`. No aperiodicity is assumed.

## Sources

- derived here, from `tendsto_of_tendsto_mul_sub`: for `0 < u ≤ 1` the Abel resolvent `R` is row-stochastic, and `R * P - R = u • (R * P - 1)` tends to `0`, so each cluster point `L` of `R` satisfies `L * P = L` and each row of `L` is a stationary distribution, hence `π`.
