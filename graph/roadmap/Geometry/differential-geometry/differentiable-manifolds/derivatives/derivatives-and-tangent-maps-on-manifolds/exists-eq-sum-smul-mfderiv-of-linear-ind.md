# Lagrange multipliers

**Lagrange multipliers** on a manifold, for independent constraints. Let `x₀` be an interior
point of a real manifold `M` modelled on a complete real normed space `E` (possibly with boundary
or corners), and let `f : M → ℝ` and a finite family `φ : ι → M → ℝ` be `C¹` at `x₀`, with
linearly independent derivatives `mfderiv I 𝓘(ℝ) (φ i) x₀`. If `f` has a local extremum at `x₀`
on the set `{x | ∀ i, φ i x = φ i x₀}`, then
`mfderiv I 𝓘(ℝ) f x₀ = ∑ i, Λ i • mfderiv I 𝓘(ℝ) (φ i) x₀` for some real numbers `Λ i`.
