# Consistency of the sandwich estimator

Let `E` be a finite-dimensional real inner product space, `P` a measure on `Ω`, and
`Ahat n, Bhat n : Ω → (E →L[ℝ] E)` random continuous linear operators on `E`. If the bread
estimators `Ahat n` converge in measure `P` to an invertible continuous linear operator `A` on `E`
and the meat estimators `Bhat n` converge in measure `P` to a continuous linear operator `B` on
`E`, then the sandwich `Ahat n⁻¹ ((Bhat n + Bhat n†) / 2) Ahat n⁻ᵀ` converges in measure `P` to
`A⁻¹ ((B + B†) / 2) A⁻ᵀ`, where `†` is the adjoint. Here `T⁻¹` is `Ring.inverse T`, which is `0`
when `T` is not invertible, and `T⁻ᵀ` is the adjoint of `T⁻¹`; no `Ahat n ω` need be invertible.
