# Consecutive Step Difference of sheared form

Let `m, n : ℕ` with `0 < n`, and put `l = Nat.gcd (m - 1) n`, using natural subtraction in
the gcd. Suppose `P (x + ((m : ℝ) - 1) / n * y) y = f x + c * y` for all real `x` and `y`,
where `(x, y) ↦ (x + ((m : ℝ) - 1) / n * y, y)` is the inverse shear. Then the step difference
`consecutiveStepDifference m n P` is `c * ((n : ℝ) / l)`.
