# Generating function of the binomial weights

For every natural number `n` and all real
`p` and `x`, `∑_{j=0}^{n} C(n, j) p^j (1 - p)^(n - j) x^j = (1 - p + p x)^n`; for `p ∈ [0, 1]`
this is `E[x^X]` for `X ∼ Bin(n, p)`.

## Sources

- derived here from the binomial theorem (`add_pow`).
