# Correlation max tail

Let `C` have positive diagonal and `|ρ_lm| ≤ 1` for each standardized entry
`ρ_lm = C_lm / √(C_ll C_mm)`. Let `Ĉ` denote available covariances of the given observations
and `r` their available correlations. If at `0 ≤ t ≤ 1/2` every entry (including the diagonal)
satisfies `P(|(Ĉ_lm−C_lm)/√(C_ll C_mm)| > t) ≤ 2 exp(−c n t²)`, then
`P(∃ l,m, |r_lm−ρ_lm| > 4t) ≤ 2d² exp(−c n t²)`. Supports and observations may be random.
The entrywise covariance tails are hypotheses; no independence of the entry errors is needed.
