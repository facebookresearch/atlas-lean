# Small-rate bounds for the occupancy probability

Let `u 0, …, u l` be pairwise distinct
and lie in `[0, m]`, and let `t ≥ 0`. Then, with the Armitage–Doll leading term
`A = (∏_{i < l} u_i) t^l / l!`,

$$e^{-m t} A \le p_l(t) \le A.$$

In particular `p_l(t) ≥ 0`, and `p_l(t) = A + O(‖u‖^{l+1})` as the rates tend to `0`
(`ProbabilityTheory.isBigO_hypoexpOccupancy_sub`).

## Sources

- R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Results, "Population Sizes", Equation (2), and Appendix A.2, Equation (A6).
