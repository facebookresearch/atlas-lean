# The injectivity diameter in coordinates

Let `τ = X + iY` be a point of the Siegel upper
half space (`Siegel.upperHalfSpace`), with `X = Re τ` and `Y = Im τ`. The injectivity diameter
`ρ(τ)` (`Siegel.injectivityDiameter`), the infimum over the nonzero pairs
`(m, n) ∈ ℤ^g × ℤ^g` of `√(Re H_τ(τ n + m, τ n + m))` for the Riemann form
`H_τ(z, w) = ᵗz Y⁻¹ w̄` (`Siegel.riemannForm`), is

$$\rho(\tau) = \inf_{(m, n) \neq (0, 0)}
\sqrt{{}^t(m + X n)\, Y^{-1} (m + X n) + {}^t n\, Y n}.$$

In Lean the pairs run over `{mn : (Fin g → ℤ) × (Fin g → ℤ) // mn ≠ 0}`, with `m = mn.1.1` and
`n = mn.1.2`, and the infimum is `iInf` in `ℝ`.

**Background.** Autissier calls the first minimum of the lattice of periods of a principally
polarized complex abelian variety `(A; L)` its injectivity diameter (p. 1), and defines it as
`ρ(A; L)`, the minimum of `√H_L(γ, γ)` over the nonzero periods `γ` (§3.1, p. 4). For
`A(ℂ) ≃ ℂ^g / (ℤ^g + τ ℤ^g)` he writes `H_L(γ, γ) = ᵗγ̄ Y⁻¹ γ` at `γ = m + τ n` and expands it as
`ᵗ(m + X n) Y⁻¹ (m + X n) + ᵗn Y n` (proof of Lemme 3.2, p. 6). The value `ᵗγ Y⁻¹ γ̄` of
`Siegel.riemannForm` at `(γ, γ)` is the conjugate of `ᵗγ̄ Y⁻¹ γ`, with the same real part.

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in arXiv:1104.5644v1: the injectivity diameter, p. 1; §3.1, Définition, p. 4; the proof of Lemme 3.2, p. 6.
