# Available Covariance

Given observation sets `t j`, let `μ_j = (∑ i ∈ t j, z i j) / #(t j)` and
`t_lm = t l ∩ t m`. The available covariance is `∑_{i ∈ t_lm} (z i l − μ_l)(z i m − μ_m)`
divided by `#t_lm`. Thus only the products use the joint panel. An empty joint panel gives
zero, not a measured covariance. The diagonal is a marginal variance with divisor `#(t l)`.
