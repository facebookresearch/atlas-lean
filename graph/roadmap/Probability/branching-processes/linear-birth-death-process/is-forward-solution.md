# Is Forward Solution

The forward Kolmogorov equations of the linear birth–death process with per-capita birth
rate `b` and death rate `d`, started from one individual at time `s`, for a family `p t n` (the
probability of `n` individuals at time `t`) with values in `[0, 1]` for `t ≥ s`: `p s` is the
point mass at `1`, each `t ↦ p t n` is continuous on `[s, ∞)`, and for `t > s`
`∂ₜ p t 0 = d t * p t 1` and
`∂ₜ p t (n + 1) = b t * n * p t n - (b t + d t) * (n + 1) * p t (n + 1)
  + d t * (n + 2) * p t (n + 2)`.
