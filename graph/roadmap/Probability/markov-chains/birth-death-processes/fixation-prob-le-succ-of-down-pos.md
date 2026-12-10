# Monotonicity of the fixation probability of a birth–death chain, from positive down-steps

Let `0 ≤ a i`, `0 ≤ b i` and `a i + b i ≤ 1` for `i ≤ N`, `a 0 = b 0 = a N = b N = 0`, and
`b i > 0` at every interior state `0 < i < N`. Then `φ i ≤ φ (i + 1)` for every `i`, where
`φ = BirthDeathChain.fixationProb a b N`.

## Sources

- derived here: the first-step equations give `φ i - φ (i - 1) = (a i / b i)(φ (i + 1) - φ i)`, so all increments have the sign of the last one, and they add up to `φ N - φ 0 = 1`.
