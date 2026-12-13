# Poisson limit of binomial point probabilities

Let `N n` be natural numbers and
`p n ∈ [0, 1]` such that `p n → 0` and `N n · p n → r` as `n → ∞`, for a rate `r ≥ 0`. Then for
every natural number `k`, the probability `C(N n, k) (p n)ᵏ (1 - p n)^(N n - k)` that the
binomial law with `N n` trials and success probability `p n` gives to `k` tends to the Poisson
probability `e^{-r} rᵏ / k!`. Mathlib's
`ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop` covers the case `N n = n`.

## Sources

- M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 3 (the standard binomial limiting argument, after W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley (1968), Chapter VI, Section 5).
