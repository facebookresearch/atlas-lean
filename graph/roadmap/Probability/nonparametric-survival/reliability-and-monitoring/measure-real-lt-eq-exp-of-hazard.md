# Survival function of a lifetime with a given hazard rate

Let `τ` be a measurable real
random variable under a probability measure `μ`, let `b ≤ T`, and let `hazard` be integrable on
`[b, T]`. Suppose that `τ` has the hazard rate `hazard` on `[b, T]`: for every `t ∈ [b, T]`,
`μ(τ ≤ t) = ∫ u in b..t, hazard u * μ(τ > u)`, that is, `τ` puts no mass at or before `b` and
has the density `hazard u * μ(τ > u)` on `(b, T]`. Then its survival function is
`μ(τ > t) = exp (-∫ u in b..t, hazard u)` for every `t ∈ [b, T]`.
