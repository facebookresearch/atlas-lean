# A concave sequence lies above the chord through its endpoints

Let `π : ℕ → ℝ` with
`π 0 = 0` whose increments `s k = π (k + 1) - π k` do not increase below `N`:
`AntitoneOn s (Set.Iio N)`. Then `i π N ≤ N π i` for every `i ≤ N`.

## Sources

- derived here, from `mul_le_mul_of_increments_monotoneOn` applied to `-π`.
