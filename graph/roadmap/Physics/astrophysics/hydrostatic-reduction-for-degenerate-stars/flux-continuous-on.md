# Flux continuous On

Continuity of the flux integral. For `0 ≤ R` and `ρ` continuous and nonnegative on
`[0, R]`, `F(y) = A(y) - B(y)/y` is continuous on `[0, R]`. At the center, where
`B(0)/0 = 0` in Lean, this follows from `0 ≤ B(y)/y ≤ A(y)`.
