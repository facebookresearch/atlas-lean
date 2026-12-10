# A strictly concave sequence lies strictly above the chord through its endpoints

Let
`π : ℕ → ℝ` with `π 0 = 0` whose increments `s k = π (k + 1) - π k` strictly decrease below `N`:
`StrictAntiOn s (Set.Iio N)`. Then `i π N < N π i` for every `1 ≤ i < N`.

## Sources

- derived here, from `mul_lt_mul_of_increments_strictMonoOn` applied to `-π`.
