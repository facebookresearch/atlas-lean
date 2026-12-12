# Fixation probabilities of a birth–death chain are limits

Let `0 ≤ a i`, `0 ≤ b i` and
`a i + b i ≤ 1` for `i ≤ N`, and `a 0 = b 0 = a N = b N = 0`. Then for every state `i`, the entry
`Pⁿ(i, N)` of the `n`-th power of `P = Matrix.of (prob a b N)` converges to
`BirthDeathChain.fixationProb a b N i` as `n → ∞`. Under these conditions `P` is a stochastic
matrix whose endpoint `N` absorbs (`BirthDeathChain.of_prob_mem_rowStochastic`,
`BirthDeathChain.of_prob_last_last`), so `Pⁿ(i, N)` is the probability that the chain started at
`i` has been absorbed at `N` by step `n`, and `BirthDeathChain.fixationProb a b N i` is the
probability that it is absorbed at `N`.

## Sources

- derived here, from `Matrix.tendsto_pow_apply_of_absorbing`.
