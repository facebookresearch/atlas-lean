# The constant term of the `j` Laurent series is `744`

The coefficient of `q⁰` in
`ModularCurve.jq = q⁻¹ · jNum`, where `jNum = E₄³ · ∏_{n ≥ 1} (1 - qⁿ)⁻²⁴`, the expansion of
`q E₄³ / Δ`, is the integer power series
`eisenstein4 ^ 3 * dedekindEtaUnitInv`, is `744`.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 19, Corollary 19.6, p. 3: "With q = e^{2πiτ} we have j(τ) = 1/q + 744 + ∑_{n=1}^∞ aₙqⁿ, where the aₙ are integers". By `ModularCurve.hasSum_jq_qParam` the series `jq` sums to `E₄³ / Δ`; that this is the source's `j = 1728 g₂³ / Δ` is not proved here.
