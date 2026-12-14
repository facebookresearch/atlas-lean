# First-step equations of the fixation probability of a birth–death chain

Let `0 ≤ a i`,
`0 ≤ b i` and `a i + b i ≤ 1` for `i ≤ N`, and `a 0 = b 0 = a N = b N = 0`. Then
`φ = BirthDeathChain.fixationProb a b N` satisfies
`φ i = a i φ (i + 1) + b i φ (i - 1) + (1 - a i - b i) φ i` at every interior state `0 < i < N`.

## Sources

- derived here, from `Matrix.limUnder_pow_apply_eq_sum_of_absorbing`.
