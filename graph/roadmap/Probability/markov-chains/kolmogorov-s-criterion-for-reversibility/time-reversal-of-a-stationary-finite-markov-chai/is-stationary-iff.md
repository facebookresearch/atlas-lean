# Stationary distributions of a stochastic matrix in matrix form

For a stochastic matrix
`P` on the finite state space `{0, 1, …, M}` and a probability distribution `π` on the same states,
`π` is stationary for `P` (`P.IsStationary π`) if and only if `π.val ᵥ* Matrix.of P.prob = π.val`.

## Sources

- derived here: both say that `∑ i, π(i) P(i, j) = π(j)` for every state `j`.
