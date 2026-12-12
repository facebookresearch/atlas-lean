# Absorption probabilities of a finite chain solve a boundary-value problem

Let `P` be a
stochastic matrix on a finite state space `X` and `B` a set of absorbing states, `P(b, b) = 1` for
`b ∈ B`, such that every state `x ∉ B` reaches `B`: `Pⁿ(x, b) > 0` for some `n ∈ ℕ` and some
`b ∈ B`. Let `z ∈ B`, and let `φ : X → ℝ` satisfy the first-step equations
`φ(x) = ∑_y P(x, y) φ(y)` at every `x ∉ B`, with `φ(z) = 1` and `φ(b) = 0` for every `b ∈ B` other
than `z`. Then `φ(x) = limUnder atTop fun n => Pⁿ(x, z)` for every state `x`: `φ(x)` is the
probability that the chain started at `x` is absorbed at `z`.

## Sources

- D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), Proposition 9.1, for an irreducible chain and boundary values given by the indicator of `z`; the statement here, with the hypothesis that every state outside `B` reaches `B`, is derived here.
