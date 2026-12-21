# The Armitage–Doll power law, with an explicit remainder

Let `u 0, …, u l` be pairwise
distinct and lie in `[0, m]`, and let `t ≥ 0`. The occupancy probability differs from the leading
term `A = (∏_{i < l} u_i) t^l / l!` by

$$0 \le A - p_l(t) \le \Big(\prod_{i < l} u_i\Big)\, \frac{m\, t^{l+1}}{l!}
\le \frac{m^{l+1} t^{l+1}}{l!},$$

so `p_l(t) = (∏_{i < l} u_i) t^l / l! + O(‖u‖^{l+1})` as the rates tend to `0`, where `‖u‖` is
the largest rate (take `m = ‖u‖`).

## Sources

- R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Results, "Population Sizes", Equation (2), and Appendix A.2, Equation (A6).
