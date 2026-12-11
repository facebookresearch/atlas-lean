# Prob

Kendall's law at time `t` of the linear birth–death process with per-capita birth rate `b`
and death rate `d` started from one individual at time `s`: `prob b d s t 0 = α(s, t)` and
`prob b d s t (n + 1) = (1 - α(s, t)) (1 - β(s, t)) β(s, t) ^ n`, with `α = extinctionProb b d s t`
and `β = geomRatio b d s t`. For rates continuous and nonnegative on `[s, ∞)` it solves the
forward equations (`isForwardSolution_prob`).
