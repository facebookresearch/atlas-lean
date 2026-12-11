# A subharmonic function lies below its harmonic extension

Let `P` be a stochastic matrix
on a finite state space `X` and `B` a finite set of absorbing states, `P(b, b) = 1` for `b ∈ B`,
such that every state `x ∉ B` reaches `B`: `Pⁿ(x, b) > 0` for some `n ∈ ℕ` and some `b ∈ B`. Let
`h_b(x) = limUnder atTop fun n => Pⁿ(x, b)`. If `u : X → ℝ` satisfies
`u(x) ≤ ∑_y P(x, y) u(y)` for every `x ∉ B`, then `u(x) ≤ ∑_{b ∈ B} h_b(x) u(b)` for every state
`x`.

## Sources

- derived here from the superharmonic case (`Matrix.sum_limUnder_pow_apply_mul_le_of_superharmonic`) applied to `-u`.
