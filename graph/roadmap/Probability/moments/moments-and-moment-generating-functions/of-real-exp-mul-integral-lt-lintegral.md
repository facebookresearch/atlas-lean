# Strict Jensen inequality for the expectation of `exp (t X)` in `(0, ∞)`

Let `μ` be a
probability measure and `X` an integrable real random variable that is not `μ`-almost everywhere
equal to a constant. If `t ≠ 0`, then
`ENNReal.ofReal (exp (t E[X])) < ∫⁻ ω, ENNReal.ofReal (exp (t X ω)) ∂μ`.

## Sources

- derived here from `ProbabilityTheory.exp_mul_integral_lt_mgf`.
