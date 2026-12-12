# Minimum of a positive definite quadratic form on a hyperplane

Let `A` be a real positive
definite matrix on a finite index type with decidable equality, `a` a nonzero vector, and `b`
any real number (including zero). Then `d = aᵀ A⁻¹ a` is positive and
`x₀ = (b / d) • (A⁻¹ a)` satisfies `aᵀ x₀ = b`. Its quadratic form value is `b² / d` and is
at most that of every `x` with `aᵀ x = b`, with equality exactly when `x = x₀`. The inverse of
`A` exists by positive definiteness and the formula never divides by zero.

The case of the all-ones normal and level one gives the weights and minimum variance in
Robert C. Merton, *An Analytic Derivation of the Efficient Portfolio Frontier*, § II, p. 1855,
following equation (13).
