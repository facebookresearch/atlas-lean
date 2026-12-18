# Coordinate Curl

For a field `F : (Fin 3 → ℝ) → (Fin 3 → ℝ)` and a point `x`, let `D` be its Fréchet derivative
at `x` and `eₖ` the kth coordinate unit vector. Component `i` of the curl is
`(D eᵢ₊₁)ᵢ₊₂ − (D eᵢ₊₂)ᵢ₊₁`, with indices modulo 3. If `F` is not Fréchet differentiable at `x`,
the curl is the zero vector.
