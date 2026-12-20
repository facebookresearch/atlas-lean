# The action of the symplectic group on the Siegel upper half space

Let
`γ = (α β; λ μ) ∈ Sp_{2g}(ℤ)`, the integral `2g × 2g` matrices with `ᵗγ J γ = J`,
`J = (0 1; -1 0)`, and let `τ ∈ 𝔖_g`. Then:

1. the matrix `λ τ + μ` is invertible;
2. `γ · τ = (α τ + β)(λ τ + μ)⁻¹` is symmetric and its imaginary part is positive definite, so
   `γ · τ ∈ 𝔖_g`;
3. `1_{2g} · τ = τ` and `(γ₁ γ₂) · τ = γ₁ · (γ₂ · τ)` for all `γ₁, γ₂ ∈ Sp_{2g}(ℤ)`.

So `(γ, τ) ↦ γ · τ` is an action of `Sp_{2g}(ℤ)` on `𝔖_g`
(`Siegel.instMulActionSymplecticGroup`), the one in condition S. 1 of Siegel's fundamental
domain.

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, §2.1, read in arXiv:0907.1458v2, condition S. 1, where `γ · τ = (α τ + β)(λ τ + μ)⁻¹`; Pazuki cites J.-I. Igusa, *Theta functions*, Springer, 1972, Chapter V, §4, for the fundamental domain.
