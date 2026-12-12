# Lowering the success probabilities lowers the fixation probability

Let `t ↦ ξ t` be a
family of success probabilities of binomial chains on `{0, …, N}` that are absorbing
(`MathlibExt.Probability.BinomialChain.IsAbsorbing`) for every `t` near `t₀`, such that
`t ↦ ξ t i` has derivative `ξ' i` at `t₀` for every state `i` and `ξ t₀` is monotone. If
`ξ' k ≤ 0` at every interior state `0 < k < N` and `ξ' k₀ < 0` at some interior state `k₀`, then
at every interior state `i`, `t ↦ fixationProb N (ξ t) i` has a negative derivative at `t₀`.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, Proposition 2(i); derived here from `MathlibExt.Probability.BinomialChain.exists_hasDerivAt_fixationProb_pos`, applied to the reflected family `t ↦ ξ (2 t₀ - t)`.
