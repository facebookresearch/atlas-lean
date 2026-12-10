# Threshold bound, value above `τ`

Let `μ` be a raw-regular probability law with no mass
on negative values and `τ ≥ quantilePrice μ 1`. With `s = μ.real (Ioi τ)` and
`R = revenueCurve μ`, `limitAtZero R + ∫_0^s rightSlope R ≤ τ * s`.
