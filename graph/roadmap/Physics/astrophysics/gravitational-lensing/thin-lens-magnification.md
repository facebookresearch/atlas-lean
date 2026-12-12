# Magnification of a thin gravitational lens

Let `U ⊆ ℝ²` be open (`ℝ²` with its
Euclidean structure and Lebesgue measure) and let the lensing potential `ψ` be `C²` on `U`. The
lens map `β θ = θ - ∇ψ θ` sends image-plane angles to source-plane angles. Write
`ψᵢⱼ θ = D²ψ θ (eᵢ, eⱼ)` for the second partial derivatives (coordinates `0, 1` play the roles
of `1, 2`), and define the convergence `κ = (ψ₁₁ + ψ₂₂) / 2`, the shear `γ₁ = (ψ₁₁ - ψ₂₂) / 2`,
`γ₂ = ψ₁₂`, `|γ| = √(γ₁² + γ₂²)`, the matrix
`A = !![1 - κ - γ₁, -γ₂; -γ₂, 1 - κ + γ₁]` and `μ = 1 / ((1 - κ)² - |γ|²)`, taken to be `0`
where the denominator vanishes. At a regular image (`det A ≠ 0`), `μ = 1 / det A` is the signed
magnification of Narayan and Bartelmann, Eq. (60); at a critical point (`det A = 0`) the value
`μ = 0` is an auxiliary convention, not a finite magnification. Then, at every point of `U`:

1. `A` is the Jacobian matrix of `β`: its `(i, j)` entry is `∂βᵢ / ∂θⱼ`;
2. the eigenvalues of `A` are `1 - κ - |γ|` and `1 - κ + |γ|` (its characteristic polynomial
   is `(X - (1 - κ - |γ|)) (X - (1 - κ + |γ|))`);
3. `det A = (1 - κ)² - |γ|²`, so `μ = 1 / det A`;
4. at every `θ₀ ∈ U` with `det A(θ₀) ≠ 0`, `β` is a `C¹` local diffeomorphism at `θ₀`, and the
   ratio `area (B(θ₀, r)) / area (β '' B(θ₀, r))` tends to `|μ(θ₀)|` as `r → 0⁺`;
5. weak lensing: if `|κ| + |γ| ≤ ε < 1 / 2`, then `μ = 1 + 2κ + O(ε²)`; the error term is
   stated with the explicit lens-independent constant `|μ - (1 + 2κ)| ≤ 16 ε²`.

## Remarks

The source's claims beyond the statement above.

For a regular image, Narayan and Bartelmann, Section 3.2, Eq. (60), give the magnification as `μ = det M = 1 / det A = 1 / [(1 - κ)² - γ²]`, where `M = A⁻¹` is the magnification tensor. They read its sign as the parity of the image (Section 3.3.2, point 3 after Eq. (64)): "The interpretation of a negative µ is that the parity of the image is reversed."

## Sources

- R. Narayan and M. Bartelmann, *Lectures on Gravitational Lensing*, arXiv:astro-ph/9606001v2 (1997), Section 3.2, Eqs. (51)–(60), which give the Jacobian matrix, its determinant and the signed magnification. The ball-area limit (item 4) and the explicit weak-lensing estimate (item 5) are consequences in this formulation, not statements printed in Eqs. (51)–(60).
