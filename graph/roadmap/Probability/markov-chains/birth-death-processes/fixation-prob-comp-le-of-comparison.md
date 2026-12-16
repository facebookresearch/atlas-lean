# Lower bound by a birth–death chain

Let `P` be a stochastic matrix on a finite state space
`X`, `B` a set of states that every state `x ∉ B` reaches (`Pⁿ(x, z) > 0` for some `n` and some
`z ∈ B`), and `κ : X → ℕ` a level that one step changes by at most one: `P(x, y) ≠ 0` implies
`κ y ≤ κ x + 1` and `κ x ≤ κ y + 1`. Let `0 ≤ a i`, `0 ≤ b i` and `a i + b i ≤ 1` for `i ≤ N`,
`a 0 = b 0 = a N = b N = 0`, and `b i > 0` for `0 < i < N`, and let
`φ = BirthDeathChain.fixationProb a b N`. Suppose that at every `x ∉ B` the probability
`Z⁺(x) = ∑_{κ y = κ x + 1} P(x, y)` of raising the level is at least `a (κ x)`, and the probability
`Z⁻(x) = ∑_{κ y + 1 = κ x} P(x, y)` of lowering it is at most `b (κ x)`. Then every `u : X → ℝ`
with `u(x) = ∑_y P(x, y) u(y)` at every `x ∉ B` and `φ (κ z) ≤ u(z)` for every `z ∈ B` satisfies
`φ (κ x) ≤ u(x)` for every state `x`.

## Sources

- E. M. Ferreira and A. G. M. Neves, J. Math. Biol. 81 (2020), 277–314 (arXiv:1811.09552), Theorem 2, proves this by a coupling for a three-type Moran process, with `κ` its number of individuals of the first type, `B` its absorbing states and `u` its fixation probability, under the further condition `a (κ x - 1) ≤ 1 - Z⁻(x)`; the statement without that condition is derived here, from `Matrix.nonpos_of_subharmonic`.
