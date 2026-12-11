# The measure with density `r e^{-r x}` on `(0, ∞)` is `expMeasure r`

For every rate
function `r : ℝ → ℝ` and every `θ`, with no condition on the sign of `r θ`, the measure with
density `x ↦ r θ e^{-r θ x}` with respect to Lebesgue measure on `(0, ∞)` (`lawOf`) is
`ProbabilityTheory.expMeasure (r θ)`. In both, negative values of the density are read as `0`,
so for `r θ ≤ 0` both sides are the zero measure; for `r θ > 0` both are the exponential law of
rate `r θ`.

## Sources

- derived here.
