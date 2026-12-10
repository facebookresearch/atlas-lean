# Log One Sub Series

The series `log(1 - X) = -Σ_{n ≥ 1} Xⁿ/n` over a commutative ring `P`, written with given
elements `inv n` for `1/n`: its coefficient in degree `n ≥ 1` is `-inv n`, and in degree `0` it
is `0`. It is not built from Mathlib's `PowerSeries.log`, which needs a `ℚ`-algebra, as `P` is not
assumed to be one (in the application, `P = W(𝓞_ℂ_[p]♭)[1/p]` has no `ℚ`-algebra instance and
`inv n` is the image of `(n : ℚ_[p])⁻¹`); when the `inv n` are the images of the `(n : K)⁻¹` of a
field `K` with `[Algebra ℚ K]`, it is the image of `PowerSeries.log K` at `-X`
(`AdicCompletion.logOneSubSeries_eq_map_rescale_log`).
