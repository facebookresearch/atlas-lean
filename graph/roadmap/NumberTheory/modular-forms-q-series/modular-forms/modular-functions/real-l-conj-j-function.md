# The `q`-expansions of the conjugates of `j(ℓτ)` for a prime `ℓ`

Let `ℓ` be a prime,
`ζ = e^{2πi/ℓ}` (`ModularCurve.PhiGen.expRootUnit`) and, for `τ` in the upper half-plane,
`t = e^{2πiτ/ℓ}`. Then, for `j = E₄³/Δ` (`WLight.jFunction`) with `q`-expansion
`j(τ) = ∑ cₘ qᵐ`, the functions `j(ℓτ)` and `j((τ + b)/ℓ)`, for `0 ≤ b < ℓ`, have the convergent
expansions `j(ℓτ) = ∑ cₘ t^{ℓ²m}` and `j((τ + b)/ℓ) = ∑ ζ^{bm} cₘ tᵐ` in `t`: these are the series
`ModularCurve.PhiGen.conj ℓ ζ 0` and `ModularCurve.PhiGen.conj ℓ ζ (b + 1)`, realized in the sense
of `ModularCurve.RealL ℓ`. Here `ℓτ` is `ModularForm.heckeDiagMatrix ℓ • τ` and `(τ + b)/ℓ` is
`ModularForm.heckeUpperMatrix ℓ b • τ`.

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025, Lecture 19, proof of Theorem 19.17, pp. 8–9.
