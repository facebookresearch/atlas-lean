# Covariance of integrals of bounded processes

Let `X : α → Ω → ℝ` and `Y : β → Ω → ℝ`
be jointly measurable (`Function.uncurry X` and `Function.uncurry Y` are measurable on `α × Ω`
and `β × Ω`) with `|X a ω| ≤ C` and `|Y b ω| ≤ D` for all indices and outcomes, let `μ` be a
probability measure and `ν₁`, `ν₂` finite measures. Then
`cov[fun ω => ∫ a, X a ω ∂ν₁, fun ω => ∫ b, Y b ω ∂ν₂; μ] = ∫ a, ∫ b, cov[X a, Y b; μ] ∂ν₂ ∂ν₁`.
