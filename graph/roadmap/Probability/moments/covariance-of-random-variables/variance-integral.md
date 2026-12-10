# Variance of the integral of a bounded process

Let `X : α → Ω → ℝ` be jointly
measurable (`Function.uncurry X` is measurable on `α × Ω`) with `|X a ω| ≤ C` for all `a` and
`ω`, let `μ` be a probability measure and `ν` a finite measure. Then
`Var[fun ω => ∫ a, X a ω ∂ν; μ] = ∫ a, ∫ b, cov[X a, X b; μ] ∂ν ∂ν`.
