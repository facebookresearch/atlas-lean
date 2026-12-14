# The entire part of the completed Epstein zeta function of a binary form

For `Im w > 0`
and every `s ∈ ℂ`, `Λ₀(w, s)` is the Mellin transform `∫_0^∞ t^{s-1} f_w(t) dt` of the function
`f_w` with `f_w(t) = Θ_w(t) - 1` for `t > 1`, `f_w(t) = Θ_w(t) - t^{-1}` for `0 < t < 1` and
`f_w(1) = 0`, where `Θ_w(t) = ∑_{(m, n) ∈ ℤ²} e^{-π t Q_w(m, n)}` (`binaryTheta`) is the theta
series of the positive definite form `Q_w(m, n) = |m + nw|² / Im w`. It is the `Λ₀` of
`binaryThetaFEPair w` (`binaryThetaFEPair_Λ₀_eq`), the entire function `Λ(w, s) + 1/s + 1/(1 - s)`,
with `Λ(w, s)` the completed Epstein zeta function of `Q_w`.

The definition is the specialisation of Mathlib's `WeakFEPair.Λ₀` and `WeakFEPair.f_modif` to the
theta function of `Q_w`. It is written for every `w ∈ ℂ` with Lean's totalised `tsum` and `mellin`,
so it has a value for every `w`; for `Im w ≤ 0` this asserts no convergence of the series or of
the integral.
