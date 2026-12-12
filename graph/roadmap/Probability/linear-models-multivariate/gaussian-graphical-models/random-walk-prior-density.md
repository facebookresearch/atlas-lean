# Random Walk Prior Density

The unnormalized density of the **first-order random-walk prior** with precision `τ` on
`x : Fin (n + 1) → ℝ`: `τ ^ (n / 2) * exp (-(τ / 2) * ∑_{i < n} (x (i + 1) - x i) ^ 2)`, with the
real power `τ ^ (n / 2)`; the precision is meant to be positive.
