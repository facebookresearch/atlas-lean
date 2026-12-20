# A convex sequence lies below the chord through its endpoints

Let `π : ℕ → ℝ` with
`π 0 = 0` whose increments `s k = π (k + 1) - π k` do not decrease below `N`:
`MonotoneOn s (Set.Iio N)`. Then `N π i ≤ i π N` for every `i ≤ N`, that is, the sequence stays
weakly below the chord through `(0, 0)` and `(N, π N)`.

## Sources

- derived here, from `∑_{k < i} s k ≤ i s_{i-1}` and `∑_{i ≤ k < N} s k ≥ (N - i) s_{i-1}`.
