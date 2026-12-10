# Raising the success probabilities raises the fixation probability

Let `t ↦ ξ t` be a
family of success probabilities of binomial chains on `{0, …, N}` that are absorbing
(`MathlibExt.Probability.BinomialChain.IsAbsorbing`) for every `t` near `t₀`, such that
`t ↦ ξ t i` has derivative `ξ' i` at `t₀` for every state `i` and `ξ t₀` is monotone. If
`ξ' k ≥ 0` at every interior state `0 < k < N` and `ξ' k₀ > 0` at some interior state `k₀`, then
at every interior state `i`, `t ↦ fixationProb N (ξ t) i` has a positive derivative at `t₀`.

## Sources

- T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018), 1–35, Proposition 2(i) and its proof (Section 5.3), through its Proposition 3, after G. L. O'Brien, Ann. Probab. 3 (1975), 80–88; derived here without a coupling: the derivatives vanish at `0` and `N` and satisfy `D i = ξ' i Φ'(ξ i) + ∑_j P(i, j) D j` with `Φ' > 0` (`ProbabilityTheory.sum_sub_mul_binomial_pos`), so they are superharmonic and lie above `0` (`Matrix.sum_limUnder_pow_apply_mul_le_of_superharmonic`), and every interior state moves to `k₀` in one step.
