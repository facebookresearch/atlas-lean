# Absorption probabilities depend differentiably on the transition matrix

Let
`P : ℝ → Matrix X X ℝ` be a family of matrices on a finite state space `X`, `B` a set of states,
`z ∈ B` and `t₀ : ℝ`, such that for every `t` near `t₀` the matrix `P t` is stochastic, every
`b ∈ B` is absorbing (`P t b b = 1`), and every state `x ∉ B` reaches `B` (`(P t)ⁿ(x, b) > 0` for
some `n ∈ ℕ` and `b ∈ B`). Let `h_t(x) = limUnder atTop fun n => (P t)ⁿ(x, z)`, and suppose that
every entry `t ↦ P t x y` has derivative `P' x y` at `t₀`. Then there is `h' : X → ℝ` such that
`t ↦ h_t(x)` has derivative `h'(x)` at `t₀` for every state `x`, `h'(b) = 0` for `b ∈ B`, and
`h'(x) = ∑_y P'(x, y) h_{t₀}(y) + ∑_y P_{t₀}(x, y) h'(y)` for every `x ∉ B`.

## Sources

- derived here. The absorption probabilities solve a nonsingular linear system (D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), Section 9.2), so the adjugate formula for the inverse (`Matrix.inv_def`) writes them as quotients of determinants of matrices with differentiable entries, which are differentiable (`DifferentiableAt.matrix_det`); the equations for `h'` come from differentiating the first-step equations.
