# Shifting a function of the integer part by one

For `f : ℕ → E`, with `E` complete and
`f 0 = 0`, and every `X ≥ 1`, `∫₀^X f ⌊x⌋₊ dx = ∫₀^{X - 1} f (⌊x⌋₊ + 1) dx`.

## Sources

- derived here: the integrand vanishes on `(0, 1)`, and `⌊x + 1⌋₊ = ⌊x⌋₊ + 1` for `x ≥ 0`.
