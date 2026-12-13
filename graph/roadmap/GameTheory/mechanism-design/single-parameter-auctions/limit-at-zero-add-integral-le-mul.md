# Threshold payment versus virtual revenue

Let `μ` be a raw-regular probability law with
no mass on negative values and `τ ≥ quantilePrice μ 1`. Let `s ∈ [0, 1]` be such that every price
strictly above `τ` sells with probability at most `s`, and `s ≤ acceptProb μ τ = μ.real (Ici τ)`.
Then `limitAtZero R + ∫_0^s rightSlope R ≤ τ * s` for `R = revenueCurve μ`. The tail masses
`μ.real (Ici τ)` and `μ.real (Ioi τ)` both satisfy the conditions on `s`
(`limitAtZero_add_integral_le_mul_acceptProb`, `limitAtZero_add_integral_le_mul_Ioi`).
