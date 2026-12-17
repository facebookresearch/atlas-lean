# Twisted divisor sums

For `k : ℕ` and Dirichlet characters `ψ` modulo `u` and `φ` modulo
`v`, `sigmaChar k ψ φ n = ∑_{d ∣ n} ψ(n / d) φ(d) d ^ k`, the divisor sum `σ_k^{ψ,φ}(n)` of
Diamond–Shurman, §4.5. It is `0` for `n = 0`, which has no divisors in Mathlib's convention, and
for the trivial characters modulo `1` it is `σ_k` (`sigmaChar_one_one`).

It is defined for every pair `(ψ, φ)`, and `∑_{n ≥ 1} σ_k^{ψ,φ}(n) qⁿ` is a formal divisor-sum
series. Only for admissible pairs, in particular with `ψ(-1) φ(-1) = (-1) ^ (k + 1)`, are the
`σ_k^{ψ,φ}(n)`, `n ≥ 1`, up to a constant factor, the coefficients of the Eisenstein series
`E_{k+1}^{ψ,φ}` of weight `k + 1` with character `ψ φ`; in weight two the trivial pair is a
separate exception, as `E₂` is not modular.
