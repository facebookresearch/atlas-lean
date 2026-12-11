# Inverse-gamma law

For real numbers `a` (shape) and `r` (rate), `invGammaMeasure a r` is
the pushforward of the gamma law `gammaMeasure a r`, whose density is
`r ^ a x ^ (a - 1) e ^ (-r x) / Γ(a)` for `x ≥ 0` and `0` for `x < 0`, along the map `x ↦ x⁻¹`.
It is the law of `1 / G` when `G` has law `gammaMeasure a r`. Lean's convention
`(0 : ℝ)⁻¹ = 0` is used for the map at `0`.

## Sources

- X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1 ("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725.
