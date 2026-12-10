# Absorption probability of a birth–death chain at the top state

Let `N ≠ 0` and let `a`
and `b` be step probabilities that are nonnegative and sum to at most `1` at every state `i ≤ N`,
that are positive at the interior states and that vanish at the endpoints,
`a 0 = b 0 = a N = b N = 0`. Then for every state `i`, the entry at `N` of the `n`-th power of
the chain's matrix converges, as `n → ∞`, to `S i / S N`, where `S` is the scale function
`BirthDeathChain.scale`. Since the state `N` absorbs, that entry is the probability that the
chain started at `i` has been absorbed at `N` by time `n`, so its limit is the probability of
absorption at `N`.

## Sources

- derived here. `BirthDeathChain.tendsto_matPow_last` is the same limit for the chain as a `StochasticMatrix`, under the additional hypothesis that absorption at an endpoint is certain; here the maximum principle `Matrix.limUnder_pow_apply_eq_of_harmonic` needs only that every state but `0` reaches `N`, as in `Domains.Biology.Ecology.BdDbMoran.fixationProbFrom_replacementMatrix_eq`.
