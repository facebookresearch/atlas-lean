# Uniqueness of the fixation probability of a birth–death chain

Let `0 ≤ a i`, `0 ≤ b i`
and `a i + b i ≤ 1` for `i ≤ N`, `a 0 = b 0 = a N = b N = 0`, and `a i > 0` at every interior
state `0 < i < N`. Then every `ψ : ℕ → ℝ` with `ψ 0 = 0`, `ψ N = 1` and
`ψ i = a i ψ (i + 1) + b i ψ (i - 1) + (1 - a i - b i) ψ i` at every interior state equals
`BirthDeathChain.fixationProb a b N` on `{0, …, N}`.

## Sources

- derived here, from `Matrix.limUnder_pow_apply_eq_of_harmonic` and `BirthDeathChain.exists_pow_apply_pos_last`: every interior state reaches `N` by up-steps.
