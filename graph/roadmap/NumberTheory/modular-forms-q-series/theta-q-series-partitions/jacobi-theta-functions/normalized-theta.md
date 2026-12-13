# The normalized theta function

`F_τ(z) = det(2y)^{1/4} ∑_{n ∈ ℤ^g} exp(iπ ᵗ(n + p) τ (n + p) + 2iπ ᵗn q)`, with `y = Im τ`,
`p = Siegel.coordP τ z` and `q = Siegel.coordQ τ z`. For `τ ∈ 𝔖_g`, `z = τ p + q`
(`Siegel.mulVec_coordP_add_coordQ`) and the series converges absolutely
(`Siegel.hasSum_normalizedTheta`). For other `τ` the value is the same formula, with Mathlib's
`tsum` and real power; there `p` and `q` need not decompose `z`.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math. Helv. 89 (2014), 343–403, §8, p. 395.
