# Data of a bounded alternating formula with `k` rounds

`bound (2 * i)` is the bound
`tᵢ₊₁(x, y₁, x₁, …, yᵢ, xᵢ)` of `yᵢ₊₁`, and `bound (2 * i + 1)` is the bound
`sᵢ₊₁(x, y₁, x₁, …, yᵢ₊₁)` of `xᵢ₊₁`; values at `n ≥ 2 * k` are not used. `matrix` is the
matrix `ϕ(x, y₁, x₁, …, yₖ, xₖ)`. The bounds guard an alternating prefix and the matrix may be
any formula; the game-theoretic witnessing theorem requires it to be quantifier-free.
