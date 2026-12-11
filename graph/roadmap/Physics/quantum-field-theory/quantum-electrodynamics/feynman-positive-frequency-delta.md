# Principal-value and positive-frequency forms of Feynman's δ₊

On every complex-valued
Schwartz function `φ` on `ℝ`, `feynmanDeltaPlus φ` is the boundary value
`lim_{ε → 0⁺} (π i)⁻¹ ∫ (x - i ε)⁻¹ φ(x) dx`. The complex principal value
`principalValuePairing φ` is the limit of the symmetric truncations of `φ(x) / x`, and
`δ₊(φ) = φ(0) + (π i)⁻¹ p.v. ∫ φ(x) / x dx`.
With the angular-frequency convention `φ̂(ω) = ∫ exp(-i ω x) φ(x) dx`, one also has
`δ₊(φ) = π⁻¹ ∫₀^∞ φ̂(ω) dω`. All integrals use Lebesgue measure and both limits are
right-sided at zero. The positive-frequency integral uses the explicit angular kernel,
corresponding to Mathlib's Fourier transform at `ω / (2 * π)`.

## Sources

- R. P. Feynman, "Space-Time Approach to Quantum Electrodynamics", Physical Review 76 (1949), 769–789, §2, Eq. (3), p. 772. https://doi.org/10.1103/PhysRev.76.769
