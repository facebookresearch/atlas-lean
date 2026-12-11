# Finiteness of Rankin's strip integrals for cusp forms

Let `f` be a cusp form of weight
`k ≥ 0` for an arithmetic subgroup `Γ` of `GL(2, ℝ)` with `1 ∈ Γ.strictPeriods`, with
`q`-expansion coefficients `a_n = (qExpansion 1 f).coeff n`, so that `f = qSeries a` on the upper
half-plane (`eq_qSeries_qExpansion`). Then for every real `σ > 1`

$$\int_0^\infty \int_0^1 |f(x + iy)|^2\, y^{\sigma + k - 2}\, dx\, dy < \infty.$$

These are the integrals whose finiteness Rankin's integral over the strip
(`rankin_integral_strip`) takes as hypotheses.

`y^k |f|²` is bounded on the upper half-plane (`CuspFormClass.petersson_bounded_left`), which
bounds the integrand by `C y^{σ - 2}` for `y` bounded, and `f = O(e^{-2π y})` as `y → ∞`
(`CuspFormClass.exp_decay_atImInfty`), which bounds it by `c² y^{σ + k - 2} e^{-4π y}` for `y`
large.
