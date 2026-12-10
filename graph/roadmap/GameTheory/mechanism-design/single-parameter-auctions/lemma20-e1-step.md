# (E1) for an algorithm-selected DIMINISH step

Given old buyer `r` (concave and
continuous on `[0, 1]`, `r(0) = 0`, price upper bound `r(x) ≤ Uo * x`, maximizer at
`sellQuantile r v`, (C1), `rightSlope r ≤ γ`, left CDF `< 1` on `(0, Uo)`, linear odds `p / lam`
on `(0, v]`, strict monopoly on `(v, Uo)`), step `D ≥ 0` and new cutoff `ub ∈ (v, Uo]` with `ub
≤ γ`, `Uo ≤ γ'`, selection invariant `1 ≤ exp (-D) * (1 + q / odds r q)` on `[v, ub)`, the
iteration data, and the pointwise/integral lower comparison input `hlower` on `[1, topVirtual
r)`. Assume `1 < v`, `lam > 0` and the other-buyer conditions `hρ1` through `hκ`. Put `rb =
diminishCurve r D ub`. With `W(x) = ∏ i ∈ s, virtualCDF (ρ i) x`, the conclusion is `∫ x in
γ'..γ, (exp (-Q x) - exp (-Q γ')) ≤ ∫ x in 1..γ, W(x) * (virtualCDF r x * exp (-Q γ) -
virtualCDF rb x * exp (-Q γ'))`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.3 (Algorithm 2 SUBROUTINE) and §5.5 (Lemma 20, inequality (E1)); this conditional step wrapper is derived here.
