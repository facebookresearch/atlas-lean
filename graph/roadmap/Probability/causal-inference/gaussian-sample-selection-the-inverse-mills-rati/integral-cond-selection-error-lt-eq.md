# Truncated mean of the selection error over the unselected event

For a measurable
`u : Ω → ℝ` with the standard normal law under a probability measure `μ` and any `c : ℝ`, the mean
of `u` under the conditional measure of the event `{ω | u ω < -c}` is
`-(φ(c) / (1 - Φ(c)))`, where `φ = gaussianPDFReal 0 1` is the standard normal density and
`Φ = cdf (gaussianReal 0 1)` its distribution function.
