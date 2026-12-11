# Has Log Ratio Expansion

The log-ratio expansion of Griffin, Ono, Rolen and Zagier in degree `d`: there are real
sequences `A` and `δ` and `g : ℕ → ℕ → ℝ` with `δ > 0`, `δ → 0`, `g j = o(δʲ)` for `3 ≤ j ≤ d`, and
`log (α (n + k) / α n) = A n k − δ n ² k² + ∑_{j=3}^{d} g j n kʲ + o(δ n ^ d)` for every `k ≤ d`.
This is the expansion in the hypothesis of
`MetaMathlibExt.eventually_jensen_hyperbolic_of_log_ratio_expansion`, without that theorem's
positivity of `α` and `A` (`A` may be any real sequence).
