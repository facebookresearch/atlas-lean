# Deligne61

The hypothesis `Deligne61`. For every `N` with `NeZero N`, every `k ≥ 2`, every Dirichlet
character `ε` mod `N`, every nonzero `f ∈ M_k(Γ₁(N))` with nebentypus `ε`
(`ModularForm.HasNebentypus ε f`), every discrete valuation ring `O ⊆ ℂ` with finite residue field,
every prime `ℓ` lying in the maximal ideal of `O` such that `ε` takes its values in `O`, and every
`a : ℕ → O` with `heckeCoeff N ε f p n = a p * qCoeff f n` for every prime `p ∤ N` and every `n`,
there are
* a field `E` with a topology making it a topological ring;
* an open subring `O_E` of `E` that is a local principal ideal ring with fraction field `E`, finite
  residue field and open maximal ideal;
* a local ring homomorphism `j : O →+* O_E`;
* a continuous homomorphism `ρ : Gal(ℚ̄/ℚ) →* GL₂(E)`

such that for every prime `p ∤ Nℓ` and every maximal ideal `𝔭` of `ℤ̄` (the integral closure of `ℤ`
in `ℚ̄`) with `𝔭 ∩ ℤ = pℤ`, `ρ` is trivial on the inertia group of `𝔭`, and every arithmetic
Frobenius element `σ` at `𝔭` has `Tr ρ(σ) = j(a_p)` and `det ρ(σ) = j(y)` for some `y ∈ O` equal
to `ε(p) p^(k-1)` in `ℂ`.
