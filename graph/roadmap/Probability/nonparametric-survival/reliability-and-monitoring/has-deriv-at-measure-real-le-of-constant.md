# Density of a lifetime with a constant hazard rate

Let `τ` be a measurable real random
variable under a probability measure `μ`, and let `T` and `κ` be real. Suppose that `τ` has the
constant hazard rate `κ` from `T`: for every `t ≥ T`, `μ(τ ≤ t) = ∫ u in T..t, κ * μ(τ > u)`.
Then at every `t > T` the distribution function `s ↦ μ(τ ≤ s)` has derivative `κ μ(τ > t)`.

## Sources

- derived here, from `measureReal_lt_eq_exp_of_constant_hazard`.
