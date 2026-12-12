# Solves Forward Equation

A family `μ` of measures on `ℝ^d` **solves the Kolmogorov forward equation** of the neutral
multitype Feller diffusion with diffusion coefficient `b`, growth rate `r` and type-change rate
matrix `γ`, on the exponentials, started at `x₀`, when

* `μ t` is a probability measure carried by `ℝ_+^d`, for every `t ≥ 0`;
* `μ 0` is the point mass at `x₀`;
* for every `φ` with `φᵢ > 0` for all `i` and every `t ≥ 0`, the Laplace transform
  `s ↦ ∫ e^{-φ·x} dμ_s(x)` has derivative `∫ (𝓛 e^{-φ·y})(x) dμ_t(x)` at `t` within `[0, ∞)`,
  where `𝓛` is `generator b r γ`.

The last condition is the forward equation in weak form, `d/dt ∫ f dμ_t = ∫ 𝓛 f dμ_t`
(`P_t' = P_t 𝓛` applied to `δ_{x₀}`), for the test functions `f(x) = e^{-φ·x}` of the Laplace
transform. Burden and Griffiths (2023, Eqs. (4) and (5), numbered as in arXiv:2107.13197v3) state
this equation for the laws of the diffusion with `b = 1/2` and `r = α`, and call their Eq. (4) a
standard backward Kolmogorov equation. Nothing is asked of `μ t` for `t < 0`. The intended
parameters are `b > 0`, real `r`, a rate matrix `γ` (`ProbabilityTheory.IsRateMatrix`) and
`x₀ ∈ ℝ_+^d`; the structure accepts any real `b`, `r`, matrix `γ` and point `x₀`.
