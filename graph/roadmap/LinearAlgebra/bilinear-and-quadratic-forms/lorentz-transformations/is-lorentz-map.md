# Is Lorentz Map

A **Lorentz map** is a function of Lorentzian space `ℝ × ℝⁿ` (time coordinate first) preserving
the Lorentz form of signature `(−, +, …, +)`: `lorentzForm (f x) (f y) = lorentzForm x y`. This is
Mathlib's `LinearMap.IsOrthogonal lorentzForm f`. No linearity is assumed; it is a consequence
(`IsLorentzMap.exists_linearMap`).
