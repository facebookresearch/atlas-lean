# Weierstrass Torsion Coeff

The coefficients of the expansion of `weierstrassTorsion N v` in powers of
`q_N = exp (2πiτ / N)`. Write `ζ = exp (2πi / N)` and `a₂ = (v 1).val`. The constant term is
`1 / 12 + ζ ^ a₂ / (1 - ζ ^ a₂) ^ 2` if `v 0 = 0` and `1 / 12` otherwise; for `r ≥ 1` the
coefficient is the sum over the divisors `d` of `r` of `r / d` times
`ζ ^ (a₂ (r / d))` if `d ≡ v 0`, plus `ζ ^ (-a₂ (r / d))` if `d ≡ -v 0`, minus `2` if `d ≡ 0`,
the congruences being modulo `N`.
