# A lifetime with any nonnegative hazard rate

Let `b ≤ T`, and let `hazard` be nonnegative
on `[b, T]` and integrable on `[b, T]`. Then there is a measurable `τ : ℝ → ℝ` that, as a random
variable under the exponential law `expMeasure 1` of mean `1`, has the hazard rate `hazard` on
`[b, T]`: for every `t ∈ [b, T]`, `P(τ ≤ t) = ∫ u in b..t, hazard u * P(τ > u)`, where `P` is
`expMeasure 1`. The proof takes for `τ E` the first time in `[b, T]` at which
`∫ u in b..t, hazard u` reaches `E`, and `T + 1` when it does not reach `E`.
