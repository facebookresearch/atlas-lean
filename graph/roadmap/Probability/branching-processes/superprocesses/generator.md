# Generator

The generator of the neutral multitype Feller diffusion with diffusion coefficient `b`, growth
rate `r` and type-change rate matrix `γ`:

`(𝓛 f)(x) = b ∑ᵢ xᵢ ∂²f/∂xᵢ²(x) + r ∑ᵢ xᵢ ∂f/∂xᵢ(x) + ∑ᵢ ∑ⱼ γⱼᵢ xⱼ ∂f/∂xᵢ(x)`,

Eq. (3) of Burden and Griffiths (2023, numbered as in arXiv:2107.13197v3) for `b = 1/2` and
`r = α`. The partial derivatives are Mathlib's line derivatives along the coordinate axes,
`∂f/∂xᵢ(x) = lineDeriv ℝ f x (Pi.single i 1)`, which are `0` where the derivative does not exist,
and `∂²f/∂xᵢ²` applies `lineDeriv` twice. The intended arguments are `x ∈ ℝ_+^d`, twice
differentiable `f`, `b > 0`, real `r` and a rate matrix `γ` (`ProbabilityTheory.IsRateMatrix`); the
definition accepts any `f`, `x`, `b`, `r` and `γ`.
