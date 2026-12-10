# The truncated theta integrals bound the integral of $\log |F_\tau|$

Let `τ_l ∈ 𝔖_g` for `l`
in a finite set of `s` elements, `F_l` the normalized theta function of `τ_l`, and
`ℓ_l(p, q) = log |F_l(τ_l p + q)|`, with values in `[-∞, +∞)` (`ENNReal.log`, `log 0 = -∞`). If
`a ∈ ℝ` satisfies, for every natural number `X`,
`a ≤ (1 / s) ∑_l ∫ log max(e^{-X}, |F_l(τ_l p + q)|) dp dq`, the integrals over the cube
`[0, 1)^g × [0, 1)^g` that represents the torus `(ℝ^g / ℤ^g)²`, then
`a ≤ (1 / s) ∑_l (∫ ℓ_l⁺ - ∫ ℓ_l⁻)` in `EReal`: the average of the integrals of `ℓ_l`, each defined
in `[-∞, +∞)`.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math. Helv. 89 (2014), 343–403, proof of Théorème 8.1, pp. 399–400.
