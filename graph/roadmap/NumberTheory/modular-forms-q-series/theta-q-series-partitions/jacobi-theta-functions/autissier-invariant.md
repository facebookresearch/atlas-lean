# Autissier's invariant of a period matrix

For a complex `g × g` matrix `τ`, let
`‖s‖ = Siegel.thetaNorm τ` and `C = [0, 1)^g × [0, 1)^g`, and on `C` let
`ℓ(p, q) = ENNReal.log ‖s‖(τ p + q)` (values in `EReal`, `log 0 = -∞`), `ℓ⁺ = ℓ.toENNReal` and
`ℓ⁻ = (-ℓ).toENNReal`. Its value is

$$I(\tau) = \int_C \ell^- - \int_C \ell^+ + \frac{1}{2} \log \int_C \lVert s \rVert^2(\tau p + q)
\, dp \, dq$$

in `EReal`, with the first two integrals lower Lebesgue integrals in `[0, +∞]` and the third the
Bochner integral of `‖s‖²(τ p + q)`, whose logarithm is `Real.log`.

**Geometric interpretation.** Let `τ ∈ Siegel.upperHalfSpace g`, that is, `τ` symmetric with
positive definite imaginary part `Y = Im τ`. Then
`‖s‖(z) = (det Y)^{1/4} exp(-π ᵗw Y⁻¹ w) |θ_τ(z)|`, with `w = Im z` and
`θ_τ(z) = ∑_{n ∈ ℤ^g} exp(iπ ᵗn τ n + 2iπ ᵗn z)`, is the metric of the cube on the section of
`O_A(Θ)` defined by `Θ = div(θ_τ)` on `A(ℂ) = ℂ^g / (ℤ^g + τ ℤ^g)`, and the image of the
Lebesgue measure on `C` under `(p, q) ↦ τ p + q` is the Haar probability measure `ν₁` on `A(ℂ)`.
The formula above is then Autissier's invariant

$$I(\tau) = -\int_{A(\mathbb{C})} \log \lVert s \rVert \, d\nu_1 + \frac{1}{2} \log
\int_{A(\mathbb{C})} \lVert s \rVert^2 \, d\nu_1,$$

where `-∫ log ‖s‖ = ∫ ℓ⁻ - ∫ ℓ⁺` as `ℓ` is bounded above, so that `∫ ℓ⁺` is finite. The second
integral equals `2^{-g/2}` (`Siegel.integral_thetaNorm_sq_mulVec_add`), so `I(τ)` takes values in
`(-∞, +∞]`. As the two norms differ by a constant factor, `I(τ) = -∫ log |F_τ|` for the
normalized theta function `F_τ` of Gaudron and Rémond (`Siegel.normalizedTheta`): this is
`Siegel.autissierInvariant_eq_neg_integral_log_normalizedTheta`.

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in arXiv:1104.5644v1, §3.1, p. 4 (the definition of `I(A; L)`) and §3.2, p. 5 (the theta section, its metric of the cube `‖s‖` and the normalization `log ∫ ‖s‖² dν₁ = -(g/2) log 2`).
