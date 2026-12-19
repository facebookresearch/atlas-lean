# Occupancy probability of a phase

For rates `u 0, …, u l` and a time `t`,

$$p_l(t) = \Big(\prod_{i=0}^{l-1} u_i\Big) \sum_{i=0}^{l}
\frac{e^{-u_i t}}{\prod_{j \le l,\ j \ne i} (u_j - u_i)}.$$

For positive pairwise distinct rates and `t ≥ 0` it is the probability `P(τ_l ≤ t < τ_{l+1})`
that a walk which leaves phase `i` after an independent exponential time of rate `u i` is in phase
`l` at time `t`, where `τ_l` is the sum of the first `l` waiting times
(`ProbabilityTheory.measure_sum_le_lt_sum_eq_hypoexpOccupancy`). For `l = 0` it is `e^{-u_0 t}`.
The definition is evaluated at any real rates and times, with `a / 0 = 0` when two rates
coincide.

## Sources

- R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2, Equations (A5) and (A6).
