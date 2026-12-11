# Population least squares with several predictors, unique minimizer

Let `Y` and `X i`,
for `i` in a finite type `ι`, be square-integrable real random variables under the probability
measure `μ`, and let `β : ι → ℝ` make the residual `Y - ∑ i, β i * X i` uncorrelated with every
`X i`. Suppose the covariance matrix of the predictors, with entries `cov[X i, X j; μ]`, is
positive definite. Then among all pairs `(a, b)` of an intercept and slopes, the expected squared
residual `∫ ω, (Y ω - a - ∑ i, b i * X i ω) ^ 2 ∂μ` is minimized exactly at `b = β` and
`a = μ[Y] - ∑ i, β i * μ[X i]`.
