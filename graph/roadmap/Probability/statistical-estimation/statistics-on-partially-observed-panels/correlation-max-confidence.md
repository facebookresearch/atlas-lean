# Correlation max confidence

Let `n,d > 0`, `c > 0`, `0 < δ ≤ 1`, and `t = √(log(2d²/δ)/(cn)) ≤ 1/2`.
For a matrix `C` with positive diagonal and `|ρ_lm| ≤ 1`, `ρ_lm = C_lm / √(C_ll C_mm)`, assume
`P(|(Ĉ_lm−C_lm)/√(C_ll C_mm)| > t) ≤ 2 exp(−c n t²)` for all available covariance entries.
Then `P(∃ l,m, |r_lm−ρ_lm| > 4t) ≤ δ` for their normalized entries `r`. For fixed `δ,c` and
`d ≥ 2` the radius is of order `√(log d/n)`; the range condition holds eventually if
`log d = o(n)`. This is a conditional confidence bound, not a proof of the entry tails.
