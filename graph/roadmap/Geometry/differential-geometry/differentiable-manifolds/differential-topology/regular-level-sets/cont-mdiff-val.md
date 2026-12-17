# Cont MDiff val

Let `𝕜` be `ℝ` or `ℂ`, `E` a finite-dimensional and `F` a complete normed space over
`𝕜`, `f : E → F` a map that is `Cⁿ` (`1 ≤ n`) on an open set `U ⊇ f ⁻¹' {y}` with `fderiv 𝕜 f x`
surjective at every point `x` of `f ⁻¹' {y}`, and `H` a finite-dimensional normed space with
`dim H + dim F = dim E`. Then the inclusion of the level set `f ⁻¹' {y}` into `E` is `Cⁿ`, for
the charts of `RegularLevelSet.chartedSpace` (which make the level set a `Cⁿ` manifold,
`RegularLevelSet.isManifold`).
