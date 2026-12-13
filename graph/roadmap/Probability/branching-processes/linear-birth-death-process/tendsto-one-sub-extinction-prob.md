# Kendall's survival probability is the limit of `1 - α(s, t)`

For birth and death rates
continuous on `[s, ∞)` with `d ≥ 0` there, `1 - α(s, t) → 1 / (1 + ∫_s^∞ d u * exp (ρ(s, u)) du)`
as `t → ∞` (`survivalProb b d s`, which is `0` when the integral diverges).
