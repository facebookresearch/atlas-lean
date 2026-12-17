# Canonical-link score and Hessian identities

For a real matrix `X` with rows indexed by a finite type `m` and columns by a finite type `k`,
responses `y : m → ℝ`, a mean function `mean : ℝ → ℝ` and a variance function `weight : ℝ → ℝ`,
a score `score : (k → ℝ) → (k → ℝ)` and a Hessian `hess : (k → ℝ) → Matrix k k ℝ` satisfy the
canonical-link GLM identities when `score β = Xᵀ (y - μ(β))` and `hess β = -Xᵀ W(β) X` for every
`β : k → ℝ`, where `μᵢ(β) = mean (X β)ᵢ` and `W(β) = diag (weight (X β)ᵢ)`. The Hessian identity
does not involve `y`.
